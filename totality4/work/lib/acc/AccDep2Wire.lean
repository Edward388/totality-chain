import lib.acc.AccScaleSum
import lib.acc.AccSignLinN
/-
  lib/acc/AccDep2Wire.lean — T46 shared library, P vs NP cell 5' (round 375, wall W60: n log n wires at depth 2).
  A depth-2 circuit of MOD_6 gates — a layer of r gates (gate i reads the form a_i mod 6 and emits h_i) under a top
  MOD_6 gate with any output map T — computing MOD_5 on n = m + 1 bits has W ≥ n (2 J − 1) / 384 wires whenever
  384 · 2^J ≤ n (dep2_nlogn), W = number of (gate, input) pairs with nonzero weight mod 6. So W = Omega(n log n).
  This is Theorem 3 (d = 1) of Chattopadhyay–Goyal–Pudlak–Therien (FOCS 2006, read in the original) for MOD_5 in
  this library's form, with the random choice of the separated input set replaced by the explicit hash family
  X_{α,β} = {j : (α j + β) mod (n! + 1) < K} (AccHashCnt, AccHashAvg) and the scale argument by AccGeoCut/AccScaleSum.
    cntS_eq, cX_mono, cnt_two, ble_false, no_success, dep2_wires, pow2_mono, dep2_nlogn
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccDep2Wire
open LibMod
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum gsum_congr cntS gval)
open LibAccDep2Sub (dep2_sub)
open LibAccHashSum (fact fact_pos)
open LibAccHashCnt (ind)
open LibAccHashAvg (cX inX)
open LibAccScaleSum (bad Sc all_fail pow2_pos)
open LibAccSignLinN (key12)

theorem cntS_eq (S : Nat → Bool) : ∀ r, cntS S r = gsum (fun i => ind (S i)) r
  | 0 => rfl
  | r + 1 => by
    show cntS S r + cond (S r) 1 0 = gsum (fun i => ind (S i)) r + ind (S r)
    rw [cntS_eq S r]; rfl

theorem cX_mono (Q : Nat → Bool) (a : Nat) : ∀ d, cX Q a ≤ cX Q (a + d)
  | 0 => Nat.le_refl _
  | d + 1 => Nat.le_trans (cX_mono Q a d) (Nat.le_add_right _ _)

theorem cX_succ (Q : Nat → Bool) (a : Nat) (h : Q a = true) : cX Q (a + 1) = cX Q a + 1 := by
  show cX Q a + ind (Q a) = cX Q a + 1
  rw [h]; rfl

theorem cnt_two (Q : Nat → Bool) (n j j' : Nat) (hjj : j < j') (hj' : j' < n) (hq : Q j = true) (hq' : Q j' = true) :
    2 ≤ cX Q n := by
  match Nat.le.dest hjj, Nat.le.dest hj' with
  | ⟨d1, e1⟩, ⟨d2, e2⟩ =>
    have a1 : 1 ≤ cX Q (j + 1) := by rw [cX_succ Q j hq]; exact Nat.le_add_left 1 _
    have a2 : 1 ≤ cX Q j' := by rw [← e1]; exact Nat.le_trans a1 (cX_mono Q (j + 1) d1)
    have a3 : 2 ≤ cX Q (j' + 1) := by rw [cX_succ Q j' hq']; exact Nat.succ_le_succ a2
    rw [← e2]; exact Nat.le_trans a3 (cX_mono Q (j' + 1) d2)

theorem ble_false (c : Nat) (h : Nat.ble 2 c = false) : c < 2 := by
  match Nat.lt_or_ge c 2 with
  | .inl l => exact l
  | .inr g => rw [Nat.ble_eq_true_of_le g] at h; exact absurd h (fun w => Bool.noConfusion w)

def Ns (a : Nat → Nat → Nat) (i j : Nat) : Bool := !(Nat.beq (md 6 (a i j)) 0)

/-- **No member is large:** otherwise the separated set gives a contradiction with dep2_sub. -/
theorem no_success (n : Nat) (a h : Nat → Nat → Nat) (r : Nat) (T : Nat → Bool)
    (hc : ∀ x, T (md 6 (gsum (gval n a h x) r)) = Nat.beq (md 5 (sw (fun _ => 1) x n)) 0) (K α β : Nat) :
    cX (inX (fact n) K α β) n + 1 ≤ 48 * (Sc (Ns a) r n K α β + 2) := by
  match Nat.lt_or_ge (cX (inX (fact n) K α β) n) (48 * (Sc (Ns a) r n K α β + 2)) with
  | .inl l => exact l
  | .inr g =>
    let X := inX (fact n) K α β
    let S : Nat → Bool := fun i => bad (Ns a i) X n
    have hS : cntS S r = Sc (Ns a) r n K α β := cntS_eq S r
    have hP : cntS X n = cX X n := cntS_eq X n
    exfalso
    apply dep2_sub X S n a h r T (12 * (Sc (Ns a) r n K α β + 1 + 1))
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
    · rw [hS]; exact key12 (Sc (Ns a) r n K α β + 1)
    · rw [hP, show 12 * (Sc (Ns a) r n K α β + 1 + 1) * 4 = 48 * (Sc (Ns a) r n K α β + 2) by lib_nat]; exact g
    · exact hc

/-- **Wire bound with free scale parameters.** -/
theorem dep2_wires (n : Nat) (a h : Nat → Nat → Nat) (r : Nat) (T : Nat → Bool) (K0 J : Nat)
    (hc : ∀ x, T (md 6 (gsum (gval n a h x) r)) = Nat.beq (md 5 (sw (fun _ => 1) x n)) 0)
    (hK : ∀ j, j < J → K0 * 2 ^ j ≤ fact n + 1) :
    n * K0 * J ≤ 4 * 48 * K0 * gsum (fun i => cX (Ns a i) n) r + 4 * 48 * (fact n + 1) :=
  all_fail (Ns a) r n K0 J 48 hK (fun j _ α β _ _ => no_success n a h r T hc (K0 * 2 ^ j) α β)

theorem pow2_mono (a : Nat) : ∀ d, 2 ^ a ≤ 2 ^ (a + d)
  | 0 => Nat.le_refl _
  | d + 1 => by
    show 2 ^ a ≤ 2 ^ (a + d) * 2
    exact Nat.le_trans (pow2_mono a d) (Nat.le_mul_of_pos_right _ (by decide))

/-- generic algebra of the final step (symbolic C, f = m!). -/
theorem fin_alg (C m f W J : Nat) (Cp : 0 < C)
    (main : (m + 1) * (8 * C * (f + 1)) * J ≤ 4 * C * (8 * C * (f + 1)) * W + 4 * C * (f * (m + 1) + 1)) :
    2 * (m + 1) * J ≤ 8 * C * W + (m + 1) := by
  have K0pos : 0 < 8 * C * (f + 1) := Nat.mul_pos (Nat.mul_pos (by decide) Cp) (Nat.succ_pos f)
  have big : 4 * C * (f * (m + 1) + 1) * 2 ≤ (m + 1) * (8 * C * (f + 1)) := by
    rw [show (m + 1) * (8 * C * (f + 1)) = 4 * C * (f * (m + 1) + 1) * 2 + 8 * C * m by lib_nat]
    exact Nat.le_add_right _ _
  have m2 := Nat.mul_le_mul_right 2 main
  have m3 : (2 * (m + 1) * J) * (8 * C * (f + 1)) ≤ (8 * C * W + (m + 1)) * (8 * C * (f + 1)) := by
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans m2 ?_)
    · lib_nat
    · rw [show (4 * C * (8 * C * (f + 1)) * W + 4 * C * (f * (m + 1) + 1)) * 2
          = 4 * C * (8 * C * (f + 1)) * W * 2 + 4 * C * (f * (m + 1) + 1) * 2 by lib_nat]
      refine Nat.le_trans (Nat.add_le_add_left big _) (Nat.le_of_eq ?_)
      lib_nat
  exact Nat.le_of_mul_le_mul_right m3 K0pos

theorem scale_ok (C m f J : Nat) (fp : 0 < f) (hJ : 8 * C * 2 ^ J ≤ m + 1) :
    ∀ j, j < J → 8 * C * (f + 1) * 2 ^ j ≤ f * (m + 1) + 1 := by
  intro j hj
  match Nat.le.dest hj with
  | ⟨d, hd⟩ =>
    have p1 : 2 ^ (j + 1) ≤ 2 ^ J := by rw [← hd]; exact pow2_mono (j + 1) d
    have p2 : 8 * C * 2 ^ (j + 1) ≤ m + 1 := Nat.le_trans (Nat.mul_le_mul_left _ p1) hJ
    have f1 : f + 1 ≤ 2 * f := by
      rw [show 2 * f = f + f by lib_nat]; exact Nat.add_le_add_left fp _
    have q : 8 * C * (f + 1) * 2 ^ j ≤ 8 * C * 2 ^ (j + 1) * f := by
      refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ f1)) (Nat.le_of_eq ?_)
      show 8 * C * (2 * f) * 2 ^ j = 8 * C * (2 ^ j * 2) * f
      generalize 2 ^ j = p
      lib_nat
    refine Nat.le_trans q (Nat.le_trans (Nat.mul_le_mul_right _ p2) ?_)
    rw [Nat.mul_comm]; exact Nat.le_add_right _ _

/-- **n log n wires.** A depth-2 MOD_6 circuit (top MOD_6, any output map) computing MOD_5 on n = m + 1 bits has
  2 n J ≤ 384 W + n (384 = 8 · 48) whenever 384 · 2^J ≤ n. -/
theorem dep2_nlogn (m : Nat) (a h : Nat → Nat → Nat) (r : Nat) (T : Nat → Bool) (J : Nat) (hJ : 8 * 48 * 2 ^ J ≤ m + 1)
    (hc : ∀ x, T (md 6 (gsum (gval (m + 1) a h x) r)) = Nat.beq (md 5 (sw (fun _ => 1) x (m + 1))) 0) :
    2 * (m + 1) * J ≤ 8 * 48 * gsum (fun i => cX (Ns a i) (m + 1)) r + (m + 1) := by
  have main := dep2_wires (m + 1) a h r T (8 * 48 * (fact m + 1)) J hc (scale_ok 48 m (fact m) J (fact_pos m) hJ)
  have e : fact (m + 1) = fact m * (m + 1) := rfl
  rw [e] at main
  exact fin_alg 48 m (fact m) _ J (by decide) main

end LibAccDep2Wire

#print axioms LibAccDep2Wire.cntS_eq
#print axioms LibAccDep2Wire.cX_mono
#print axioms LibAccDep2Wire.cX_succ
#print axioms LibAccDep2Wire.cnt_two
#print axioms LibAccDep2Wire.ble_false
#print axioms LibAccDep2Wire.no_success
#print axioms LibAccDep2Wire.dep2_wires
#print axioms LibAccDep2Wire.pow2_mono
#print axioms LibAccDep2Wire.fin_alg
#print axioms LibAccDep2Wire.scale_ok
#print axioms LibAccDep2Wire.dep2_nlogn
