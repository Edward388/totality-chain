/-
  lib/GaussTwo.lean — T46 shared library, cycle 314 (G4-1): list part of Gauss's lemma for (2).

  p = 2h + 1 odd, f(j) = 2j (2j ≤ h), p − 2j (2j > h):
    dist_rng, oneTo h (= [1..h]), mem_oneTo
    f_range        1 ≤ j ≤ h ⇒ 1 ≤ f(j) ≤ h
    f_inj          f(i) = f(j) ⇒ i = j          (mixed cases would give p = 2(i + j) even)
    f_perm         [f(1), …, f(h)] and [1..h] are distinct-element lists with the same elements
  Lean 4 core only, no axioms.
-/
import lib.CopDivSum
import lib.ProdPerm
import lib.LegInv
import lib.QuartHasse

namespace LibGaussTwo
open LibPoly LibSum LibCopDivSum LibProdPerm

theorem dist_rng : ∀ n, Dist (rng n)
  | 0 => trivial
  | n + 1 => dist_append (rng n) [n] (dist_rng n) ⟨(fun _ h => nomatch h), trivial⟩ (fun x hx hn => by
      cases hn with
      | head => exact Nat.lt_irrefl _ (LibBinom.mem_rng hx)
      | tail _ h => exact nomatch h)

def oneTo (h : Nat) : List Nat := (rng h).map (fun i => i + 1)

theorem mem_oneTo {h x : Nat} (hx : x ∈ oneTo h) : 1 ≤ x ∧ x ≤ h := by
  obtain ⟨i, hi, e⟩ := LibEulerFF.mem_map_inv (fun i => i + 1) hx
  rw [← e]; exact ⟨Nat.succ_le_succ (Nat.zero_le i), LibBinom.mem_rng hi⟩

theorem oneTo_mem {h x : Nat} (h1 : 1 ≤ x) (h2 : x ≤ h) : x ∈ oneTo h := by
  obtain ⟨i, e⟩ := LibNatSub.le_ex h1
  rw [e, show 1 + i = i + 1 by lib_nat]
  exact LibFFInst.mem_map_of (fun i => i + 1) (LibFFInst.mem_rng_of h i (by rw [e, show 1 + i = i + 1 by lib_nat] at h2; exact h2))

theorem dist_oneTo (h : Nat) : Dist (oneTo h) :=
  LibDist.dist_map _ (rng h) (dist_rng h) (fun x y _ _ e => Nat.succ.inj e)

theorem len_oneTo (h : Nat) : (oneTo h).length = h := by
  unfold oneTo; rw [LibEulerFF.len_map]
  induction h with
  | zero => rfl
  | succ n ih => show (rng n ++ [n]).length = n + 1; rw [LibEulerFF.len_app, ih]; rfl

def fG (h j : Nat) : Nat := cond (Nat.ble (2 * j) h) (2 * j) ((2 * h + 1) - 2 * j)

theorem fG_small {h j : Nat} (hs : 2 * j ≤ h) : fG h j = 2 * j := by
  unfold fG; rw [Nat.ble_eq_true_of_le hs]; rfl

theorem fG_large {h j : Nat} (hl : h < 2 * j) : fG h j = (2 * h + 1) - 2 * j := by
  unfold fG
  cases e : Nat.ble (2 * j) h with
  | false => rfl
  | true => exact absurd (Nat.le_of_ble_eq_true e) (Nat.not_le_of_lt hl)

theorem fG_range {h j : Nat} (h1 : 1 ≤ j) (h2 : j ≤ h) : 1 ≤ fG h j ∧ fG h j ≤ h := by
  cases Nat.lt_or_ge h (2 * j) with
  | inr hs =>
    rw [fG_small hs]
    exact ⟨Nat.le_trans h1 (by rw [show 2 * j = j + j by lib_nat]; exact Nat.le_add_right j j), hs⟩
  | inl hl =>
    rw [fG_large hl]
    obtain ⟨d, hd⟩ := LibNatSub.le_ex (show 2 * j ≤ 2 * h + 1 from
      Nat.le_trans (show 2 * j ≤ 2 * h by rw [show 2 * j = j + j by lib_nat, show 2 * h = h + h by lib_nat]; exact Nat.add_le_add h2 h2)
        (Nat.le_succ _))
    rw [hd, LibNatSub.add_sub_l]
    obtain ⟨e, he⟩ := LibNatSub.le_ex (show h + 1 ≤ 2 * j from hl)
    constructor
    · -- d ≥ 1: 2j ≤ 2h < 2h + 1
      cases d with
      | zero =>
        exfalso
        have : 2 * h + 1 = 2 * j := by rw [hd]; lib_nat
        exact LibQuartHasse.even_ne_odd j h (this.symm.trans (by lib_nat))
      | succ d' => exact Nat.succ_le_succ (Nat.zero_le d')
    · -- d ≤ h: 2h + 1 = 2j + d, 2j ≥ h + 1
      apply LibQuartHasse.le_cancel_l (2 * j)
      rw [← hd, he]
      rw [show h + 1 + e + h = 2 * h + 1 + e by lib_nat]; exact Nat.le_add_right _ _

theorem fG_inj {h i j : Nat} (hi : i ≤ h) (hj : j ≤ h) (e : fG h i = fG h j) : i = j := by
  cases Nat.lt_or_ge h (2 * i) with
  | inr si =>
    cases Nat.lt_or_ge h (2 * j) with
    | inr sj =>
      rw [fG_small si, fG_small sj] at e
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) e
    | inl lj =>
      exfalso
      rw [fG_small si, fG_large lj] at e
      have hle : 2 * j ≤ 2 * h + 1 := Nat.le_trans (show 2 * j ≤ 2 * h by
        rw [show 2 * j = j + j by lib_nat, show 2 * h = h + h by lib_nat]; exact Nat.add_le_add hj hj) (Nat.le_succ _)
      have : 2 * (i + j) = 2 * h + 1 := by
        rw [show 2 * (i + j) = 2 * i + 2 * j by lib_nat, e, LibNatSub.sub_add hle]
      exact LibQuartHasse.even_ne_odd (i + j) h this
  | inl li =>
    cases Nat.lt_or_ge h (2 * j) with
    | inr sj =>
      exfalso
      rw [fG_large li, fG_small sj] at e
      have hle : 2 * i ≤ 2 * h + 1 := Nat.le_trans (show 2 * i ≤ 2 * h by
        rw [show 2 * i = i + i by lib_nat, show 2 * h = h + h by lib_nat]; exact Nat.add_le_add hi hi) (Nat.le_succ _)
      have : 2 * (i + j) = 2 * h + 1 := by
        rw [show 2 * (i + j) = 2 * j + 2 * i by lib_nat, ← e, LibNatSub.sub_add hle]
      exact LibQuartHasse.even_ne_odd (i + j) h this
    | inl lj =>
      rw [fG_large li, fG_large lj] at e
      have hli : 2 * i ≤ 2 * h + 1 := Nat.le_trans (show 2 * i ≤ 2 * h by
        rw [show 2 * i = i + i by lib_nat, show 2 * h = h + h by lib_nat]; exact Nat.add_le_add hi hi) (Nat.le_succ _)
      have hlj : 2 * j ≤ 2 * h + 1 := Nat.le_trans (show 2 * j ≤ 2 * h by
        rw [show 2 * j = j + j by lib_nat, show 2 * h = h + h by lib_nat]; exact Nat.add_le_add hj hj) (Nat.le_succ _)
      have : 2 * i = 2 * j := by
        rw [← LibLegInv.sub_sub_self' (2 * h + 1) (2 * i) hli, e, LibLegInv.sub_sub_self' (2 * h + 1) (2 * j) hlj]
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) this

theorem mem_or_not (x : Nat) : ∀ l : List Nat, x ∈ l ∨ ¬ x ∈ l
  | [] => Or.inr (fun h => nomatch h)
  | a :: l => by
    cases Nat.decEq x a with
    | isTrue e => rw [e]; exact Or.inl (.head _)
    | isFalse e =>
      cases mem_or_not x l with
      | inl h => exact Or.inl (.tail _ h)
      | inr h => exact Or.inr (fun h' => by
          cases h' with
          | head => exact e rfl
          | tail _ h'' => exact h h'')

theorem len_remN (x : Nat) : ∀ l : List Nat, x ∈ l → (remN x l).length + 1 = l.length
  | [], h => nomatch h
  | a :: l, h => by
    show (cond (Nat.beq a x) l (a :: remN x l)).length + 1 = l.length + 1
    cases e : Nat.beq a x with
    | true => rfl
    | false =>
      have hx : x ∈ l := by
        cases h with
        | head => exact absurd (LibMod.beq_self x) (by rw [e]; exact fun h => Bool.noConfusion h)
        | tail _ h' => exact h'
      show (remN x l).length + 1 + 1 = l.length + 1
      rw [len_remN x l hx]

/-- **[f(1), …, f(h)] is a rearrangement of [1..h].** -/
theorem fG_perm (h : Nat) :
    Dist ((oneTo h).map (fG h)) ∧ (∀ x, x ∈ (oneTo h).map (fG h) → x ∈ oneTo h) ∧ (∀ x, x ∈ oneTo h → x ∈ (oneTo h).map (fG h)) := by
  have hd : Dist ((oneTo h).map (fG h)) := LibDist.dist_map _ _ (dist_oneTo h) (fun x y hx hy e =>
    fG_inj (mem_oneTo hx).2 (mem_oneTo hy).2 e)
  have hsub : ∀ x, x ∈ (oneTo h).map (fG h) → x ∈ oneTo h := fun x hx => by
    obtain ⟨j, hj, e⟩ := LibEulerFF.mem_map_inv (fG h) hx
    have r := fG_range (mem_oneTo hj).1 (mem_oneTo hj).2
    rw [← e]; exact oneTo_mem r.1 r.2
  refine ⟨hd, hsub, fun x hx => ?_⟩
  cases mem_or_not x ((oneTo h).map (fG h)) with
  | inl hin => exact hin
  | inr hn =>
    exfalso
    have hsub' : ∀ y, y ∈ (oneTo h).map (fG h) → y ∈ remN x (oneTo h) := fun y hy =>
      mem_rem (fun e => hn (by rw [← e]; exact hy)) (hsub y hy)
    have hl := LibDist.sub_len _ _ hd hsub'
    have hr := len_remN x (oneTo h) hx
    rw [LibEulerFF.len_map, len_oneTo] at hl
    rw [len_oneTo] at hr
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_eq hr)) hl)

end LibGaussTwo
#print axioms LibGaussTwo.fG_range
#print axioms LibGaussTwo.fG_inj
#print axioms LibGaussTwo.fG_perm

#print axioms LibGaussTwo.dist_rng
#print axioms LibGaussTwo.mem_oneTo
#print axioms LibGaussTwo.oneTo_mem
#print axioms LibGaussTwo.dist_oneTo
#print axioms LibGaussTwo.len_oneTo
#print axioms LibGaussTwo.fG_small
#print axioms LibGaussTwo.fG_large
#print axioms LibGaussTwo.mem_or_not
#print axioms LibGaussTwo.len_remN
