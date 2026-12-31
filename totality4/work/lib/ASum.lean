/-
  lib/ASum.lean — T46 shared library (G2439, for agent1 T48 (coefficients of the CM form)):
  a(n) = Σ_{N β = n, β normalized} β as a list sum over lib/NormList.nrmL, and a(p) = tr π for split p.
    ND            no-duplicates (own inductive)
    nd_ints, nd_collect, nd_grid, nd_nrmL     nrmL has no duplicates
    pair_list     a duplicate-free list whose members are exactly a ≠ b is [a, b] or [b, a]
    aS            a(n) := sumL (nrmL k e n)
    a_split       p split, p ≠ d, π = (x, y) normalized of norm p ⇒ a(p) = (2x + y, 0)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormList
import lib.NormSplit

namespace LibASum
open LibInt LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibNrmDec LibBoxBound
  LibNormList LibNormSplit LibHeckeS

inductive ND {α : Type} : List α → Prop
  | nil : ND []
  | cons {a : α} {L : List α} : (a ∈ L → False) → ND L → ND (a :: L)

theorem ints_sound : ∀ (m : Nat) (z : Int), z ∈ ints m → z.natAbs ≤ m
  | 0, _, List.Mem.head _ => Nat.le_refl 0
  | m + 1, _, List.Mem.head _ => Nat.le_refl (m + 1)
  | m + 1, _, List.Mem.tail _ (List.Mem.head _) => Nat.le_refl (m + 1)
  | m + 1, z, List.Mem.tail _ (List.Mem.tail _ h) => Nat.le_succ_of_le (ints_sound m z h)

theorem nd_ints : ∀ m : Nat, ND (ints m)
  | 0 => ND.cons (fun h => nomatch h) ND.nil
  | m + 1 => by
    refine ND.cons (fun h => ?_) (ND.cons (fun h => ?_) (nd_ints m))
    · cases h with
      | tail _ h' => exact Nat.not_succ_le_self m (ints_sound m _ h')
    · exact Nat.not_succ_le_self m (ints_sound m _ h)

theorem collect_fst (f : Int → Int → Bool) (y : Int) : ∀ (xs : List Int) (g : Int × Int), g ∈ collect f y xs → g.1 ∈ xs
  | [], _, h => nomatch h
  | x :: xs, g, h => by
    cases hf : f x y with
    | false =>
      have : collect f y (x :: xs) = collect f y xs := by show cond (f x y) _ _ = _; rw [hf]; rfl
      rw [this] at h; exact List.Mem.tail x (collect_fst f y xs g h)
    | true =>
      have : collect f y (x :: xs) = (x, y) :: collect f y xs := by show cond (f x y) _ _ = _; rw [hf]; rfl
      rw [this] at h
      cases h with
      | head => exact List.Mem.head xs
      | tail _ h' => exact List.Mem.tail x (collect_fst f y xs g h')

theorem nd_collect (f : Int → Int → Bool) (y : Int) : ∀ xs : List Int, ND xs → ND (collect f y xs)
  | [], _ => ND.nil
  | x :: xs, ND.cons hx hxs => by
    show ND (cond (f x y) _ _)
    cases f x y with
    | false => exact nd_collect f y xs hxs
    | true => exact ND.cons (fun h => hx (collect_fst f y xs _ h)) (nd_collect f y xs hxs)

theorem grid_snd (f : Int → Int → Bool) (xs : List Int) : ∀ (ys : List Int) (g : Int × Int), g ∈ grid f xs ys → g.2 ∈ ys
  | [], _, h => nomatch h
  | y :: ys, g, h => by
    cases mem_app_or _ _ h with
    | inl h1 => rw [(collect_sound f y xs g h1).1]; exact List.Mem.head ys
    | inr h2 => exact List.Mem.tail y (grid_snd f xs ys g h2)

theorem nd_app {α : Type} : ∀ (L1 L2 : List α), ND L1 → ND L2 → (∀ x, x ∈ L1 → x ∈ L2 → False) → ND (L1 ++ L2)
  | [], _, _, h2, _ => h2
  | a :: L1, L2, ND.cons ha h1, h2, hd => by
    refine ND.cons (fun h => ?_) (nd_app L1 L2 h1 h2 (fun x hx hx2 => hd x (List.Mem.tail a hx) hx2))
    cases mem_app_or L1 L2 h with
    | inl h' => exact ha h'
    | inr h' => exact hd a (List.Mem.head L1) h'

theorem nd_grid (f : Int → Int → Bool) (xs : List Int) (hxs : ND xs) : ∀ ys : List Int, ND ys → ND (grid f xs ys)
  | [], _ => ND.nil
  | y :: ys, ND.cons hy hys =>
    nd_app _ _ (nd_collect f y xs hxs) (nd_grid f xs hxs ys hys) (fun g h1 h2 => by
      have e := (collect_sound f y xs g h1).1
      have := grid_snd f xs ys g h2
      rw [e] at this; exact hy this)

theorem nd_nrmL (k e n : Nat) : ND (nrmL k e n) := nd_grid _ _ (nd_ints _) _ (nd_ints _)

theorem mem_cons_split {α : Type} {x c : α} {L : List α} (h : x ∈ c :: L) : x = c ∨ x ∈ L := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ h' => exact Or.inr h'

/-- **A duplicate-free list with members exactly a ≠ b.** -/
theorem pair_list {α : Type} (a b : α) (hab : a ≠ b) (L : List α) (hL : ND L) (hm : ∀ g, g ∈ L ↔ (g = a ∨ g = b)) :
    L = [a, b] ∨ L = [b, a] := by
  cases L with
  | nil => exact absurd ((hm a).2 (Or.inl rfl)) (fun h => nomatch h)
  | cons c L' =>
    cases hL with
    | cons hc hL' =>
      have rest : ∀ (u v : α), u ≠ v → c = u → (∀ g, g ∈ L' → g = v) → v ∈ L' → L' = [v] := by
        intro u v _ _ hsub hv
        cases L' with
        | nil => exact absurd hv (fun h => nomatch h)
        | cons w L'' =>
          cases hL' with
          | cons hw _ =>
            have ew : w = v := hsub w (List.Mem.head L'')
            cases L'' with
            | nil => rw [ew]
            | cons z L3 =>
              exfalso
              have ez : z = v := hsub z (List.Mem.tail w (List.Mem.head L3))
              exact hw (by rw [ew, ← ez]; exact List.Mem.head L3)
      cases (hm c).1 (List.Mem.head L') with
      | inl eca =>
        have hsub : ∀ g, g ∈ L' → g = b := fun g hg => by
          cases (hm g).1 (List.Mem.tail c hg) with
          | inl ega => exact absurd (by rw [eca, ← ega]; exact hg) hc
          | inr egb => exact egb
        have hb : b ∈ L' := by
          cases mem_cons_split ((hm b).2 (Or.inr rfl)) with
          | inl e => exact absurd (e.trans eca).symm hab
          | inr h => exact h
        rw [rest a b hab eca hsub hb, eca]; exact Or.inl rfl
      | inr ecb =>
        have hsub : ∀ g, g ∈ L' → g = a := fun g hg => by
          cases (hm g).1 (List.Mem.tail c hg) with
          | inl ega => exact ega
          | inr egb => exact absurd (by rw [ecb, ← egb]; exact hg) hc
        have ha : a ∈ L' := by
          cases mem_cons_split ((hm a).2 (Or.inl rfl)) with
          | inl e => exact absurd (e.trans ecb) hab
          | inr h => exact h
        rw [rest b a (fun e => hab e.symm) ecb hsub ha, ecb]; exact Or.inr rfl

def sumL : List (Int × Int) → Int × Int
  | [] => (0, 0)
  | g :: L => add g (sumL L)

/-- a(n), the sum of the normalized elements of norm n. -/
def aS (k e n : Nat) : Int × Int := sumL (nrmL k e n)

theorem norm_cj (K x y : Int) : Nm K (cj (x, y)) = N K x y := by
  show N K (x + y) (-y) = N K x y; unfold N; lib_int

/-- **a(p) = tr π.** -/
theorem a_split (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) :
    aS k e p = (2 * x + y, 0) := by
  have hd : ¬ IDv (p : Int) (4 * ((k + 2 : Nat) : Int) - 1) := by
    rw [hK]; exact p_ndvd_d (prime_of_table h1 hp) hp1 hpd
  have hne := split_ne hP hp1 _ x y hd hxy
  have hm : ∀ g, g ∈ nrmL k e p ↔ (g = (x, y) ∨ g = cj (x, y)) := fun g => by
    refine (nrmL_iff k e p g).trans ⟨fun ⟨hg1, hg2⟩ => split_two k e h1 hp hn hpm hK hP hp1 x y hxy hπ g hg1 hg2, ?_⟩
    intro h
    cases h with
    | inl e1 => rw [e1]; exact ⟨hxy, hπ⟩
    | inr e2 => rw [e2]; exact ⟨(norm_cj _ x y).trans hxy, nrm_cj _ hK (x, y) hπ⟩
  show sumL (nrmL k e p) = _
  cases pair_list _ _ hne _ (nd_nrmL k e p) hm with
  | inl e1 =>
    rw [e1]
    show ((x + ((x + y) + 0), y + (-y + 0)) : Int × Int) = (2 * x + y, 0)
    exact pair_eq (by lib_int) (by lib_int)
  | inr e2 =>
    rw [e2]
    show (((x + y) + (x + 0), -y + (y + 0)) : Int × Int) = (2 * x + y, 0)
    exact pair_eq (by lib_int) (by lib_int)

/-- d = 163: a(41) = tr(−1, 1) = −1. -/
theorem ex_a41 : aS 39 162 41 = (-1, 0) := by decide +kernel

end LibASum

#print axioms LibASum.ints_sound
#print axioms LibASum.nd_ints
#print axioms LibASum.nd_nrmL
#print axioms LibASum.pair_list
#print axioms LibASum.a_split
#print axioms LibASum.ex_a41

#print axioms LibASum.collect_fst
#print axioms LibASum.nd_collect
#print axioms LibASum.grid_snd
#print axioms LibASum.nd_app
#print axioms LibASum.nd_grid
#print axioms LibASum.mem_cons_split
#print axioms LibASum.norm_cj
