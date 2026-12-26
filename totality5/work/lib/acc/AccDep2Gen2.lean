import lib.acc.AccDep2Hard
import lib.acc.AccDep2Wire
/-
  lib/acc/AccDep2Gen2.lean — T46 shared library, P vs NP cell 5' (round 378, wall W60: n log n wires, general target).
  RHard f n C: every restriction of f to an input set X with |X| ≥ C (s + 2) (others 0) is Hard6 for s + 1 forms.
  For such f, a depth-2 circuit of MOD_6 gates (layer + top MOD_6 gate, any output map) computing f on n = m + 1
  bits has 2 n J ≤ 8 C W + n wires whenever 8 C 2^J ≤ n (dep2_nlogn_gen); MOD_5 is RHard with C = 48 (rhard_mod5).
  An NP target enters by proving RHard for it.
    hard_congr, rhard_mod5, no_success_g, dep2_wires_g, dep2_nlogn_gen
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccDep2Gen2
open LibMod
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum cntS gval)
open LibAccDep2Sub (emb)
open LibAccDep2Hard (Hard6 hard_mod5 dep2_sub_g emb_mod5)
open LibAccHashSum (fact fact_pos)
open LibAccHashAvg (cX inX)
open LibAccScaleSum (bad Sc all_fail)
open LibAccDep2Wire (Ns cntS_eq ble_false cnt_two scale_ok fin_alg)
open LibAccSignLinN (key12)

def RHard (f : (Nat → Bool) → Bool) (n C : Nat) : Prop :=
  ∀ (P : Nat → Bool) (s : Nat), C * (s + 2) ≤ cntS P n → Hard6 (fun y => f (emb P y)) (cntS P n) (s + 1)

theorem hard_congr (g g' : (Nat → Bool) → Bool) (k s : Nat) (e : ∀ y, g y = g' y) (h : Hard6 g' k s) : Hard6 g k s :=
  fun A Out hinv hc => h A Out hinv (fun y => (hc y).trans (e y))

/-- **MOD_5 is restriction-hard with C = 48.** -/
theorem rhard_mod5 (n : Nat) : RHard (fun x => Nat.beq (md 5 (sw (fun _ => 1) x n)) 0) n 48 := by
  intro P s hs
  apply hard_congr _ (fun y => Nat.beq (md 5 (sw (fun _ => 1) y (cntS P n))) 0) _ _ (fun y => emb_mod5 P n y)
  apply hard_mod5 (cntS P n) (s + 1) (12 * (s + 1 + 1)) (key12 (s + 1))
  rw [show 12 * (s + 1 + 1) * 4 = 48 * (s + 2) by lib_nat]
  exact hs

theorem no_success_g (n : Nat) (a h : Nat → Nat → Nat) (r : Nat) (T : Nat → Bool) (f : (Nat → Bool) → Bool) (C : Nat)
    (Cp : 0 < C) (hR : RHard f n C) (hc : ∀ x, T (md 6 (gsum (gval n a h x) r)) = f x) (K α β : Nat) :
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
    apply dep2_sub_g X S n a h r T f _ kpos _ hc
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

theorem dep2_wires_g (n : Nat) (a h : Nat → Nat → Nat) (r : Nat) (T : Nat → Bool) (f : (Nat → Bool) → Bool)
    (C K0 J : Nat) (Cp : 0 < C) (hR : RHard f n C) (hc : ∀ x, T (md 6 (gsum (gval n a h x) r)) = f x)
    (hK : ∀ j, j < J → K0 * 2 ^ j ≤ fact n + 1) :
    n * K0 * J ≤ 4 * C * K0 * gsum (fun i => cX (Ns a i) n) r + 4 * C * (fact n + 1) :=
  all_fail (Ns a) r n K0 J C hK (fun j _ α β _ _ => no_success_g n a h r T f C Cp hR hc (K0 * 2 ^ j) α β)

/-- **n log n wires for any restriction-hard target.** -/
theorem dep2_nlogn_gen (m : Nat) (a h : Nat → Nat → Nat) (r : Nat) (T : Nat → Bool) (f : (Nat → Bool) → Bool)
    (C J : Nat) (Cp : 0 < C) (hR : RHard f (m + 1) C) (hJ : 8 * C * 2 ^ J ≤ m + 1)
    (hc : ∀ x, T (md 6 (gsum (gval (m + 1) a h x) r)) = f x) :
    2 * (m + 1) * J ≤ 8 * C * gsum (fun i => cX (Ns a i) (m + 1)) r + (m + 1) := by
  have main := dep2_wires_g (m + 1) a h r T f C (8 * C * (fact m + 1)) J Cp hR hc (scale_ok C m (fact m) J (fact_pos m) hJ)
  have e : fact (m + 1) = fact m * (m + 1) := rfl
  rw [e] at main
  exact fin_alg C m (fact m) _ J Cp main

end LibAccDep2Gen2

#print axioms LibAccDep2Gen2.hard_congr
#print axioms LibAccDep2Gen2.rhard_mod5
#print axioms LibAccDep2Gen2.no_success_g
#print axioms LibAccDep2Gen2.dep2_wires_g
#print axioms LibAccDep2Gen2.dep2_nlogn_gen
