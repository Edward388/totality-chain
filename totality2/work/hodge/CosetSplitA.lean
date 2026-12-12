/-
  hodge/CosetSplitA.lean — T41 cycle 1932 (goal G862c, step 3e, part A): the halved doubled character
  Fq = 7p :: F_p (F_p = FamBal.fam p i₀, p = 14a + v, v ∈ {3, 5}) and its three kinds of elements:
  ordinary 1 + 14k (residue 1 mod 14), special s* = 1 + 14i₀ + 6p (residue 5 or 3), and 7p (residue 7).
    io, isp, ih      indicators of the three kinds (io + isp + ih = 1 everywhere)
    fq_totals        over Fq: Σ io + 1 = p, Σ isp = 1, Σ ih = 1
    split_counts     for (A, B) ∈ splits Fq: the counts add up as above, and |A| = Σ_A io + Σ_A isp + Σ_A ih
    sum_decomp       for A ⊆ Fq: Σ_A x = n₁ + δ(1 + 6p) + η·7p + 14K
  Lean 4 core plus hodge/FamIndec3, hodge/Q4Conv (splits_props); no axioms.
-/
import hodge.FamIndec3
import hodge.Q4Conv

namespace CosetSplitA
open GcdHand ModHand OrbitSum PermSum FamMod FamArith Indecomp FamIndec3 FamBal QFamPrime

def sst (p i0 : Nat) : Nat := 1 + 14 * i0 + 6 * p
def ih (p x : Nat) : Nat := if Nat.beq x (7 * p) then 1 else 0
def isp (p i0 x : Nat) : Nat := if Nat.beq x (7 * p) then 0 else if Nat.beq x (sst p i0) then 1 else 0
def io (p i0 x : Nat) : Nat := if Nat.beq x (7 * p) then 0 else if Nat.beq x (sst p i0) then 0 else 1
def Fq (p i0 : Nat) : List Nat := 7 * p :: fam p i0

theorem res_of (x r q : Nat) (hr : r < 14) (h : x = r + q * 14) : x % 14 = r := by
  rw [h, add_mul_mod' r 14 (Nat.succ_pos 13) q, mod_lt' r 14 hr]

theorem beq_false_res (x y : Nat) (h : x % 14 ≠ y % 14) : Nat.beq x y = false := by
  cases e : Nat.beq x y with
  | false => rfl
  | true => exact absurd (by rw [Nat.eq_of_beq_eq_true e]) h

theorem res_ord (k : Nat) : (1 + 14 * k) % 14 = 1 := res_of _ 1 k (Nat.succ_lt_succ (Nat.succ_pos 12)) (by lib_nat)

theorem res_half (a v : Nat) (hv : v = 3 ∨ v = 5) : (7 * (14 * a + v)) % 14 = 7 := by
  rcases hv with h | h <;> subst h
  · exact res_of _ 7 (1 + 7 * a) (Nat.le.intro (k := 6) rfl) (by lib_nat)
  · exact res_of _ 7 (2 + 7 * a) (Nat.le.intro (k := 6) rfl) (by lib_nat)

/-- the residue of s* is 5 (v = 3) or 3 (v = 5): neither 1 nor 7 -/
theorem res_sst (a v i0 : Nat) (hv : v = 3 ∨ v = 5) :
    (sst (14 * a + v) i0) % 14 ≠ 1 ∧ (sst (14 * a + v) i0) % 14 ≠ 7 := by
  rcases hv with h | h <;> subst h
  · rw [res_of _ 5 (1 + i0 + 6 * a) (Nat.le.intro (k := 8) rfl) (by unfold sst; lib_nat)]
    exact ⟨fun e => Nat.noConfusion (Nat.succ.inj e), fun e => by
      have e' : (5 : Nat) = 7 := e
      exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj e')))))⟩
  · rw [res_of _ 3 (2 + i0 + 6 * a) (Nat.le.intro (k := 10) rfl) (by unfold sst; lib_nat)]
    exact ⟨fun e => Nat.noConfusion (Nat.succ.inj e), fun e => by
      have e' : (3 : Nat) = 7 := e
      exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj e')))⟩

theorem one_ne_seven : (1 : Nat) ≠ 7 := fun e => Nat.noConfusion (Nat.succ.inj e)

/-- the kinds of the three element types -/
theorem kind_ord (a v i0 k : Nat) (hv : v = 3 ∨ v = 5) :
    io (14 * a + v) i0 (1 + 14 * k) = 1 ∧ isp (14 * a + v) i0 (1 + 14 * k) = 0 ∧ ih (14 * a + v) (1 + 14 * k) = 0 := by
  have h7 : Nat.beq (1 + 14 * k) (7 * (14 * a + v)) = false := by
    apply beq_false_res; rw [res_ord, res_half a v hv]; exact one_ne_seven
  have hs : Nat.beq (1 + 14 * k) (sst (14 * a + v) i0) = false := by
    apply beq_false_res; rw [res_ord]; exact fun e => (res_sst a v i0 hv).1 e.symm
  unfold io isp ih; rw [h7, hs]; exact ⟨rfl, rfl, rfl⟩

theorem kind_sst (a v i0 : Nat) (hv : v = 3 ∨ v = 5) :
    io (14 * a + v) i0 (sst (14 * a + v) i0) = 0 ∧ isp (14 * a + v) i0 (sst (14 * a + v) i0) = 1
      ∧ ih (14 * a + v) (sst (14 * a + v) i0) = 0 := by
  have h7 : Nat.beq (sst (14 * a + v) i0) (7 * (14 * a + v)) = false := by
    apply beq_false_res; rw [res_half a v hv]; exact (res_sst a v i0 hv).2
  unfold io isp ih; rw [h7, beq_refl']; exact ⟨rfl, rfl, rfl⟩

theorem kind_half (a v i0 : Nat) :
    io (14 * a + v) i0 (7 * (14 * a + v)) = 0 ∧ isp (14 * a + v) i0 (7 * (14 * a + v)) = 0
      ∧ ih (14 * a + v) (7 * (14 * a + v)) = 1 := by
  unfold io isp ih; rw [beq_refl']; exact ⟨rfl, rfl, rfl⟩

theorem kind_sum (p i0 x : Nat) : io p i0 x + isp p i0 x + ih p x = 1 := by
  unfold io isp ih
  cases Nat.beq x (7 * p) <;> cases Nat.beq x (sst p i0) <;> rfl

/-- the elements of F_p -/
theorem fam_kind (p i0 x : Nat) (hx : x ∈ fam p i0) : x = sst p i0 ∨ ∃ k, k < p ∧ k ≠ i0 ∧ x = 1 + 14 * k := by
  have ⟨k, hk, ek⟩ := gl_mem _ p x hx
  cases e : Nat.beq k i0 with
  | true =>
    have ek0 := Nat.eq_of_beq_eq_true e
    left; rw [← ek]
    show (if Nat.beq k i0 = true then 1 + 14 * k + 6 * p else 1 + 14 * k) = _
    rw [e, ek0]; rfl
  | false =>
    right; refine ⟨k, hk, (fun h => by rw [h, beq_refl'] at e; exact nomatch e), ?_⟩
    rw [← ek]
    show (if Nat.beq k i0 = true then 1 + 14 * k + 6 * p else 1 + 14 * k) = _
    rw [e]; rfl

theorem gs_add3 (f g h : Nat → Nat) : ∀ L : List Nat, gs f L + gs g L + gs h L = gs (fun x => f x + g x + h x) L
  | [] => rfl
  | x :: L => by
    show (f x + gs f L) + (g x + gs g L) + (h x + gs h L) = (f x + g x + h x) + gs (fun x => f x + g x + h x) L
    rw [← gs_add3 f g h L]; lib_nat

theorem gs_one : ∀ L : List Nat, gs (fun _ => 1) L = L.length
  | [] => rfl
  | _ :: L => by show 1 + gs (fun _ => 1) L = L.length + 1; rw [gs_one L]; lib_nat

theorem gs_congr' (f g : Nat → Nat) (h : ∀ x, f x = g x) : ∀ L : List Nat, gs f L = gs g L
  | [] => rfl
  | x :: L => by show f x + gs f L = g x + gs g L; rw [h x, gs_congr' f g h L]

/-- |A| = n₁ + δ + η -/
theorem len_counts (p i0 : Nat) (L : List Nat) : gs (io p i0) L + gs (isp p i0) L + gs (ih p) L = L.length := by
  rw [gs_add3, ← gs_one L]
  exact gs_congr' _ _ (fun x => kind_sum p i0 x) L

theorem sumF_const' (C : Nat) : ∀ n, sumF (fun _ => C) n = n * C
  | 0 => by show 0 = 0 * C; lib_nat
  | n + 1 => by show sumF (fun _ => C) n + C = (n + 1) * C; rw [sumF_const' C n]; lib_nat

theorem sum_ite (α β i0 p : Nat) (hi : i0 < p) :
    sumF (fun k => if Nat.beq k i0 = true then α else β) p + β = p * β + α := by
  have r := sumF_replace (fun k => if Nat.beq k i0 = true then α else β) (fun _ => β) i0 (fun k hk => by
    cases e : Nat.beq k i0 with
    | true => exact absurd (Nat.eq_of_beq_eq_true e) hk
    | false => rfl) p hi
  have r' : sumF (fun k => if Nat.beq k i0 = true then α else β) p + β
      = sumF (fun _ => β) p + (if Nat.beq i0 i0 = true then α else β) := r
  rw [beq_refl', sumF_const'] at r'
  exact r'

/-- an indicator g composed with the family generator is α at i₀ and β elsewhere -/
theorem fam_ind (a v i0 : Nat) (g : Nat → Nat) (α β : Nat) (hs : g (sst (14 * a + v) i0) = α)
    (ho : ∀ k, g (1 + 14 * k) = β) (hi : i0 < 14 * a + v) :
    gs g (fam (14 * a + v) i0) + β = (14 * a + v) * β + α := by
  unfold fam
  rw [gl_gs]
  have e : ∀ k, k < 14 * a + v → g ((fun k => if Nat.beq k i0 then 1 + 14 * k + 6 * (14 * a + v) else 1 + 14 * k) k)
      = (if Nat.beq k i0 = true then α else β) := by
    intro k _
    cases eb : Nat.beq k i0 with
    | true =>
      have ek := Nat.eq_of_beq_eq_true eb
      subst ek
      show g (if Nat.beq k k = true then 1 + 14 * k + 6 * (14 * a + v) else 1 + 14 * k) = _
      rw [eb]; exact hs
    | false =>
      show g (if Nat.beq k i0 = true then 1 + 14 * k + 6 * (14 * a + v) else 1 + 14 * k) = _
      rw [eb]; exact ho k
  rw [sumF_congr_lt _ _ _ e]
  exact sum_ite α β i0 _ hi

theorem tot_ih (a v i0 : Nat) (hv : v = 3 ∨ v = 5) (hi : i0 < 14 * a + v) :
    gs (ih (14 * a + v)) (Fq (14 * a + v) i0) = 1 := by
  have h := fam_ind a v i0 (ih (14 * a + v)) 0 0 (kind_sst a v i0 hv).2.2 (fun k => (kind_ord a v i0 k hv).2.2) hi
  show ih (14 * a + v) (7 * (14 * a + v)) + gs (ih (14 * a + v)) (fam (14 * a + v) i0) = 1
  rw [(kind_half a v i0).2.2]
  rw [show (14 * a + v) * 0 + 0 = 0 by lib_nat] at h
  rw [show gs (ih (14 * a + v)) (fam (14 * a + v) i0) = 0 from h]

theorem tot_isp (a v i0 : Nat) (hv : v = 3 ∨ v = 5) (hi : i0 < 14 * a + v) :
    gs (isp (14 * a + v) i0) (Fq (14 * a + v) i0) = 1 := by
  have h := fam_ind a v i0 (isp (14 * a + v) i0) 1 0 (kind_sst a v i0 hv).2.1 (fun k => (kind_ord a v i0 k hv).2.1) hi
  show isp (14 * a + v) i0 (7 * (14 * a + v)) + gs (isp (14 * a + v) i0) (fam (14 * a + v) i0) = 1
  rw [(kind_half a v i0).2.1]
  rw [show (14 * a + v) * 0 + 1 = 1 by lib_nat] at h
  rw [show gs (isp (14 * a + v) i0) (fam (14 * a + v) i0) = 1 from h]

theorem tot_io (a v i0 : Nat) (hv : v = 3 ∨ v = 5) (hi : i0 < 14 * a + v) :
    gs (io (14 * a + v) i0) (Fq (14 * a + v) i0) + 1 = 14 * a + v := by
  have h := fam_ind a v i0 (io (14 * a + v) i0) 0 1 (kind_sst a v i0 hv).1 (fun k => (kind_ord a v i0 k hv).1) hi
  show io (14 * a + v) i0 (7 * (14 * a + v)) + gs (io (14 * a + v) i0) (fam (14 * a + v) i0) + 1 = 14 * a + v
  rw [(kind_half a v i0).1]
  rw [show (14 * a + v) * 1 + 0 = 14 * a + v by lib_nat] at h
  rw [show 0 + gs (io (14 * a + v) i0) (fam (14 * a + v) i0) + 1 = gs (io (14 * a + v) i0) (fam (14 * a + v) i0) + 1 by lib_nat]
  exact h

/-- Σ_A x = n₁ + δ(1 + 6p) + η·7p + 14K for A ⊆ Fq -/
theorem sum_decomp (a v i0 : Nat) (hv : v = 3 ∨ v = 5) : ∀ A : List Nat, (∀ x, x ∈ A → x ∈ Fq (14 * a + v) i0) →
    ∃ K, gs (fun x => x) A = gs (io (14 * a + v) i0) A + gs (isp (14 * a + v) i0) A * (1 + 6 * (14 * a + v))
      + gs (ih (14 * a + v)) A * (7 * (14 * a + v)) + 14 * K
  | [], _ => ⟨0, by show 0 = 0 + 0 * _ + 0 * _ + 14 * 0; lib_nat⟩
  | x :: A, hA => by
    have ⟨K, hK⟩ := sum_decomp a v i0 hv A (fun y hy => hA y (List.Mem.tail _ hy))
    have hx : x ∈ 7 * (14 * a + v) :: fam (14 * a + v) i0 := hA x (List.Mem.head _)
    show ∃ K', x + gs (fun x => x) A = (io (14 * a + v) i0 x + gs (io (14 * a + v) i0) A)
        + (isp (14 * a + v) i0 x + gs (isp (14 * a + v) i0) A) * (1 + 6 * (14 * a + v))
        + (ih (14 * a + v) x + gs (ih (14 * a + v)) A) * (7 * (14 * a + v)) + 14 * K'
    rw [hK]
    cases hx with
    | head =>
      have ⟨e1, e2, e3⟩ := kind_half a v i0
      rw [e1, e2, e3]; exact ⟨K, by lib_nat⟩
    | tail _ hf =>
      rcases fam_kind _ i0 x hf with e | ⟨k, _, _, e⟩
      · subst e
        have ⟨e1, e2, e3⟩ := kind_sst a v i0 hv
        rw [e1, e2, e3]; exact ⟨K + i0, by unfold sst; lib_nat⟩
      · subst e
        have ⟨e1, e2, e3⟩ := kind_ord a v i0 k hv
        rw [e1, e2, e3]; exact ⟨K + k, by lib_nat⟩

end CosetSplitA

#print axioms CosetSplitA.res_of
#print axioms CosetSplitA.beq_false_res
#print axioms CosetSplitA.res_ord
#print axioms CosetSplitA.res_half
#print axioms CosetSplitA.res_sst
#print axioms CosetSplitA.kind_ord
#print axioms CosetSplitA.kind_sst
#print axioms CosetSplitA.kind_half
#print axioms CosetSplitA.kind_sum
#print axioms CosetSplitA.fam_kind
#print axioms CosetSplitA.gs_add3
#print axioms CosetSplitA.gs_one
#print axioms CosetSplitA.gs_congr'
#print axioms CosetSplitA.len_counts
#print axioms CosetSplitA.sumF_const'
#print axioms CosetSplitA.sum_ite
#print axioms CosetSplitA.fam_ind
#print axioms CosetSplitA.tot_ih
#print axioms CosetSplitA.tot_isp
#print axioms CosetSplitA.tot_io
#print axioms CosetSplitA.sum_decomp
