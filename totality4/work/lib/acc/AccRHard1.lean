import lib.acc.AccDep2Gen2
import lib.acc.AccDep2Gen
/-
  lib/acc/AccRHard1.lean — T46 shared library, P vs NP cell 5' (round 397, request of window 5: base point 1).
  Restriction hardness with the inputs outside the free set fixed to 1: emb1 P y j = !P j || y (cntS P j) (the AND
  case: the restriction of AND_n is AND on the free inputs). RHard1 f n C: C (s + 2) ≤ |P| gives Hard6 of
  f ∘ emb1 P on the |P|-cube with s + 1 forms. dep2_sub1 is the depth-2 separation on such a subcube (each form
  splits as a constant from the fixed ones plus a form of the free part, sw_emb1), and dep2_nlogn1 is the n log n
  wire bound for MOD_6 depth-2 circuits (layer + top MOD_6, any output map) computing an RHard1 target.
    sw_xcongr, emb1_mix, sw_emb1, dep2_sub1, no_success1, dep2_wires1, dep2_nlogn1
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccRHard1
open LibMod
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum gsum_congr cntS selF cnt_lt gval)
open LibAccDep2Sub (lnz lnz_lt lnz_spec sel_mem)
open LibAccDep2Hard (Hard6 dep2_sep_g)
open LibAccDep2Gen (mixF sw_mix)
open LibAccHashSum (fact fact_pos)
open LibAccHashAvg (cX inX)
open LibAccScaleSum (bad Sc all_fail)
open LibAccDep2Wire (Ns cntS_eq ble_false cnt_two scale_ok fin_alg)

/-- inputs outside P fixed to 1. -/
def emb1 (P y : Nat → Bool) : Nat → Bool := fun j => !P j || y (cntS P j)

def RHard1 (f : (Nat → Bool) → Bool) (n C : Nat) : Prop :=
  ∀ (P : Nat → Bool) (s : Nat), C * (s + 2) ≤ cntS P n → Hard6 (fun y => f (emb1 P y)) (cntS P n) (s + 1)

theorem sw_xcongr (a : Nat → Nat) (x x' : Nat → Bool) (h : ∀ j, x j = x' j) : ∀ n, sw a x n = sw a x' n
  | 0 => rfl
  | n + 1 => by
    show sw a x n + cond (x n) (a n) 0 = sw a x' n + cond (x' n) (a n) 0
    rw [sw_xcongr a x x' h n, h n]

theorem emb1_mix (P y : Nat → Bool) (j : Nat) : emb1 P y j = mixF P (fun _ => true) y j := by
  show (!P j || y (cntS P j)) = cond (P j) (y (cntS P j)) true
  cases P j <;> rfl

/-- a form on emb1 inputs: constant from the fixed ones plus a form of the free part. -/
theorem sw_emb1 (P y : Nat → Bool) (a : Nat → Nat) (n : Nat) :
    sw a (emb1 P y) n = sw (fun j => cond (P j) 0 (a j)) (fun _ => true) n + sw (fun t => a (selF P n t)) y (cntS P n) := by
  rw [sw_xcongr a _ _ (emb1_mix P y) n, sw_mix]

/-- **Depth-2 separation on a subcube with the other inputs fixed to 1.** -/
theorem dep2_sub1 (P : Nat → Bool) (S : Nat → Bool) (n : Nat) (a h : Nat → Nat → Nat) (r : Nat) (T : Nat → Bool)
    (f : (Nat → Bool) → Bool)
    (hsep : ∀ i, i < r → S i = false → ∀ j j', j < n → j' < n → P j = true → P j' = true →
      Nat.beq (md 6 (a i j)) 0 = false → Nat.beq (md 6 (a i j')) 0 = false → j = j')
    (kpos : 0 < cntS P n) (hard : Hard6 (fun y => f (emb1 P y)) (cntS P n) (cntS S r + 1))
    (hc : ∀ x, T (md 6 (gsum (gval n a h x) r)) = f x) : False := by
  have npos : 0 < n := by
    cases n with
    | zero => exact absurd kpos (Nat.lt_irrefl 0)
    | succ m => exact Nat.succ_pos m
  let a' : Nat → Nat → Nat := fun i t => a i (selF P n t)
  let h' : Nat → Nat → Nat := fun i z => h i (md 6 (sw (fun j => cond (P j) 0 (a i j)) (fun _ => true) n + z))
  let J' : Nat → Nat := fun i => cond (P (lnz P (a i) n)) (cntS P (lnz P (a i) n)) 0
  apply dep2_sep_g S (cntS P n) a' h' J' r T (fun y => f (emb1 P y)) _ hard
  · intro y
    have e := hc (emb1 P y)
    have g : gsum (gval n a h (emb1 P y)) r = gsum (gval (cntS P n) a' h' y) r := by
      apply gsum_congr
      intro i _
      show h i (md 6 (sw (a i) (emb1 P y) n))
        = h i (md 6 (sw (fun j => cond (P j) 0 (a i j)) (fun _ => true) n + md 6 (sw (a' i) y (cntS P n))))
      rw [sw_emb1 P y (a i) n, md_add_r (by decide : 0 < 6)]
    rw [g] at e
    exact e
  · intro i hi hS
    have spec := lnz_spec P (a i) n (hsep i hi hS)
    cases hq : P (lnz P (a i) n)
    · refine ⟨?_, ?_⟩
      · show cond (P (lnz P (a i) n)) _ 0 < _
        rw [hq]; exact kpos
      · intro t ht _
        match sel_mem P n t ht with
        | ⟨m1, m2, _⟩ =>
          exact spec _ m1 m2 (fun e => by rw [← e, m2] at hq; exact absurd hq (fun w => Bool.noConfusion w))
    · refine ⟨?_, ?_⟩
      · show cond (P (lnz P (a i) n)) (cntS P (lnz P (a i) n)) 0 < _
        rw [hq]; exact cnt_lt P _ n hq (lnz_lt P (a i) n npos)
      · intro t ht hne
        match sel_mem P n t ht with
        | ⟨m1, m2, m3⟩ =>
          exact spec _ m1 m2 (fun e => hne (by
            show t = cond (P (lnz P (a i) n)) (cntS P (lnz P (a i) n)) 0
            rw [hq, ← e, m3]; rfl))

theorem no_success1 (n : Nat) (a h : Nat → Nat → Nat) (r : Nat) (T : Nat → Bool) (f : (Nat → Bool) → Bool) (C : Nat)
    (Cp : 0 < C) (hR : RHard1 f n C) (hc : ∀ x, T (md 6 (gsum (gval n a h x) r)) = f x) (K α β : Nat) :
    cX (inX (fact n) K α β) n + 1 ≤ C * (Sc (Ns a) r n K α β + 2) := by
  match Nat.lt_or_ge (cX (inX (fact n) K α β) n) (C * (Sc (Ns a) r n K α β + 2)) with
  | .inl l => exact l
  | .inr g =>
    let X := inX (fact n) K α β
    let S : Nat → Bool := fun i => bad (Ns a i) X n
    have hS : cntS S r = Sc (Ns a) r n K α β := cntS_eq S r
    have hP : cntS X n = cX X n := cntS_eq X n
    have g' : C * (Sc (Ns a) r n K α β + 2) ≤ cntS X n := by rw [hP]; exact g
    have kpos : 0 < cntS X n :=
      Nat.lt_of_lt_of_le (Nat.mul_pos Cp (Nat.succ_pos _)) g'
    exfalso
    apply dep2_sub1 X S n a h r T f _ kpos _ hc
    · intro i _ hb j j' hj hj' pj pj' nj nj'
      have lt2 := ble_false _ hb
      have qj : (Ns a i j && X j) = true := by
        show (!(Nat.beq (md 6 (a i j)) 0) && X j) = true
        rw [nj, pj]; rfl
      have qj' : (Ns a i j' && X j') = true := by
        show (!(Nat.beq (md 6 (a i j')) 0) && X j') = true
        rw [nj', pj']; rfl
      match Nat.lt_or_ge j j' with
      | .inl l => exact absurd (cnt_two _ n j j' l hj' qj qj') (Nat.not_le_of_gt lt2)
      | .inr g1 =>
        match Nat.lt_or_ge j' j with
        | .inl l => exact absurd (cnt_two _ n j' j l hj qj' qj) (Nat.not_le_of_gt lt2)
        | .inr g2 => exact Nat.le_antisymm g2 g1
    · rw [hS]; exact hR X _ g'

theorem dep2_wires1 (n : Nat) (a h : Nat → Nat → Nat) (r : Nat) (T : Nat → Bool) (f : (Nat → Bool) → Bool)
    (C K0 J : Nat) (Cp : 0 < C) (hR : RHard1 f n C) (hc : ∀ x, T (md 6 (gsum (gval n a h x) r)) = f x)
    (hK : ∀ j, j < J → K0 * 2 ^ j ≤ fact n + 1) :
    n * K0 * J ≤ 4 * C * K0 * gsum (fun i => cX (Ns a i) n) r + 4 * C * (fact n + 1) :=
  all_fail (Ns a) r n K0 J C hK (fun j _ α β _ _ => no_success1 n a h r T f C Cp hR hc (K0 * 2 ^ j) α β)

/-- **n log n wires for any RHard1 target (base point 1).** -/
theorem dep2_nlogn1 (m : Nat) (a h : Nat → Nat → Nat) (r : Nat) (T : Nat → Bool) (f : (Nat → Bool) → Bool)
    (C J : Nat) (Cp : 0 < C) (hR : RHard1 f (m + 1) C) (hJ : 8 * C * 2 ^ J ≤ m + 1)
    (hc : ∀ x, T (md 6 (gsum (gval (m + 1) a h x) r)) = f x) :
    2 * (m + 1) * J ≤ 8 * C * gsum (fun i => cX (Ns a i) (m + 1)) r + (m + 1) := by
  have main := dep2_wires1 (m + 1) a h r T f C (8 * C * (fact m + 1)) J Cp hR hc (scale_ok C m (fact m) J (fact_pos m) hJ)
  have e : fact (m + 1) = fact m * (m + 1) := rfl
  rw [e] at main
  exact fin_alg C m (fact m) _ J Cp main

end LibAccRHard1

#print axioms LibAccRHard1.sw_xcongr
#print axioms LibAccRHard1.emb1_mix
#print axioms LibAccRHard1.sw_emb1
#print axioms LibAccRHard1.dep2_sub1
#print axioms LibAccRHard1.no_success1
#print axioms LibAccRHard1.dep2_wires1
#print axioms LibAccRHard1.dep2_nlogn1
