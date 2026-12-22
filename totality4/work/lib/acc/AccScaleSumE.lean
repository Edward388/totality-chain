/-
  lib/acc/AccScaleSumE.lean — T46 shared library, P vs NP cell 5' (round 462, wall W60: all scales failing, additive
  slack). AccScaleSum.all_fail with the per-member failure |X| + 1 <= C Sc + E for any E (the original is E = 2C):
  n K0 J <= 4 C K0 W + 2 E M, M = n! + 1 (all_failE, via scale_avgE). With E = 2C + A this separates an additive
  slack A (e.g. the modulus q of MOD_q) from the multiplicative constant C.
    scale_avgE, all_failE
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccScaleSum
namespace LibAccScaleSumE
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashSum (gsum_swap gsum_add fact)
open LibAccHashCnt (ind gsum_const)
open LibAccHashAvg (gsum_le gsum_mul cX pX bad_le swap3 inX sumX sumP)
open LibAccGeoCut (wsum wsum_one geo pow2_add)

open LibAccScaleSum (bad Sc sB sB_le_one sB_le_pairs pX_le_sq wsum_add wsum_mul wsum_gsum wsum_pow wsum_congr_lt wsum_mono_lt wsum_c pow2_pos)

theorem scale_avgE (Ns : Nat → Nat → Bool) (r n K C E : Nat) (hK : K ≤ fact n + 1)
    (hF : ∀ a b, a < fact n + 1 → b < fact n + 1 → cX (inX (fact n) K a b) n + 1 ≤ C * Sc Ns r n K a b + E) :
    n * ((fact n + 1) * K) + (fact n + 1) * (fact n + 1)
      ≤ C * gsum (fun i => sB (Ns i) n K) r + E * ((fact n + 1) * (fact n + 1)) := by
  have s1 := gsum_le _ _ (fact n + 1) (fun a ha => gsum_le _ _ (fact n + 1) (fun b hb => hF a b ha hb))
  rw [gsum_congr _ (fun a => gsum (fun b => cX (inX (fact n) K a b) n) (fact n + 1) + (fact n + 1) * 1) (fact n + 1)
      (fun a _ => by rw [gsum_add, gsum_const]), gsum_add, sumX (fact n) K n hK, gsum_const] at s1
  refine Nat.le_trans (Nat.le_of_eq (by rw [Nat.mul_one])) (Nat.le_trans s1 (Nat.le_of_eq ?_))
  rw [gsum_congr _ (fun a => C * gsum (fun b => Sc Ns r n K a b) (fact n + 1) + (fact n + 1) * E) (fact n + 1)
      (fun a _ => by rw [gsum_add, gsum_mul, gsum_const]),
    gsum_add, gsum_mul, gsum_const]
  have sw : gsum (fun a => gsum (fun b => Sc Ns r n K a b) (fact n + 1)) (fact n + 1) = gsum (fun i => sB (Ns i) n K) r :=
    swap3 (fun a b i => ind (bad (Ns i) (inX (fact n) K a b) n)) (fact n + 1) r
  rw [sw]
  generalize gsum (fun i => sB (Ns i) n K) r = G
  generalize fact n + 1 = M
  lib_nat

/-- **All scales failing, additive slack E.** -/
theorem all_failE (Ns : Nat → Nat → Bool) (r n K0 J C E : Nat) (hK : ∀ j, j < J → K0 * 2 ^ j ≤ fact n + 1)
    (hF : ∀ j, j < J → ∀ a b, a < fact n + 1 → b < fact n + 1 →
      cX (inX (fact n) (K0 * 2 ^ j) a b) n + 1 ≤ C * Sc Ns r n (K0 * 2 ^ j) a b + E) :
    n * K0 * J ≤ 4 * C * K0 * gsum (fun i => cX (Ns i) n) r + 2 * E * (fact n + 1) := by
  let M := fact n + 1
  let s : Nat → Nat → Nat := fun i j => cond (Nat.blt j J) (sB (Ns i) n (K0 * 2 ^ j)) 0
  have hsA : ∀ i j, s i j ≤ M * M := by
    intro i j
    show cond (Nat.blt j J) _ 0 ≤ _
    cases Nat.blt j J
    · exact Nat.zero_le _
    · exact sB_le_one _ n _
  have hsB : ∀ i j, s i j ≤ (cX (Ns i) n * cX (Ns i) n * (K0 * K0)) * (2 ^ j * 2 ^ j) := by
    intro i j
    show cond (Nat.blt j J) _ 0 ≤ _
    cases hb : Nat.blt j J
    · exact Nat.zero_le _
    · refine Nat.le_trans (sB_le_pairs _ n _ (hK j (Nat.le_of_ble_eq_true hb))) ?_
      refine Nat.le_trans (Nat.mul_le_mul_right _ (pX_le_sq (Ns i) n)) (Nat.le_of_eq ?_)
      generalize cX (Ns i) n = d
      generalize 2 ^ j = p
      lib_nat
  have hg : ∀ i, wsum (s i) J ≤ 4 * (cX (Ns i) n * M * K0) * 2 ^ J := by
    intro i
    apply geo (s i) (M * M) (cX (Ns i) n * cX (Ns i) n * (K0 * K0)) (cX (Ns i) n * M * K0) J (hsA i) (hsB i)
    apply Nat.le_of_eq
    generalize cX (Ns i) n = d
    lib_nat
  have per : ∀ j, j < J → n * (M * (K0 * 2 ^ j)) + M * M ≤ C * gsum (fun i => s i j) r + E * (M * M) := by
    intro j hj
    have e : gsum (fun i => s i j) r = gsum (fun i => sB (Ns i) n (K0 * 2 ^ j)) r := by
      apply gsum_congr
      intro i _
      show cond (Nat.blt j J) _ 0 = _
      rw [LibAccSignQ.blt_lt hj]; rfl
    rw [e]
    exact scale_avgE Ns r n (K0 * 2 ^ j) C E (hK j hj) (hF j hj)
  have tot := wsum_mono_lt _ _ J per
  rw [wsum_add (fun j => n * (M * (K0 * 2 ^ j))) (fun _ => M * M) J,
    wsum_add (fun j => C * gsum (fun i => s i j) r) (fun _ => E * (M * M)) J,
    wsum_mul C (fun j => gsum (fun i => s i j) r) J, wsum_gsum s r J, wsum_c (E * (M * M)) J,
    wsum_congr_lt (fun j => n * (M * (K0 * 2 ^ j))) (fun j => (n * M * K0) * 2 ^ j) J (fun j _ => by lib_nat),
    wsum_mul (n * M * K0) (fun j => 2 ^ j) J, wsum_pow] at tot
  have g2 := gsum_le _ _ r (fun i _ => hg i)
  have w1 := wsum_one J
  have bound : n * M * K0 * (J * 2 ^ J) ≤ (4 * C * K0 * gsum (fun i => cX (Ns i) n) r + 2 * E * M) * (M * 2 ^ J) := by
    have t1 := Nat.le_trans (Nat.le_add_right _ _) tot
    refine Nat.le_trans t1 ?_
    have g3 : C * gsum (fun i => wsum (s i) J) r ≤ C * (4 * M * K0 * 2 ^ J * gsum (fun i => cX (Ns i) n) r) := by
      refine Nat.mul_le_mul_left C (Nat.le_trans g2 (Nat.le_of_eq ?_))
      rw [← gsum_mul]
      apply gsum_congr
      intro i _
      generalize cX (Ns i) n = d
      lib_nat
    have g4 : E * (M * M) * wsum (fun _ => 1) J ≤ E * (M * M) * (2 * 2 ^ J) :=
      Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_add_right _ 2) w1)
    refine Nat.le_trans (Nat.add_le_add g3 g4) (Nat.le_of_eq ?_)
    generalize gsum (fun i => cX (Ns i) n) r = Wt
    generalize 2 ^ J = p
    lib_nat
  have pos : 0 < M * 2 ^ J := Nat.mul_pos (Nat.succ_pos _) (pow2_pos J)
  refine Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.le_of_eq ?_) bound) pos
  generalize 2 ^ J = p
  lib_nat

end LibAccScaleSumE

#print axioms LibAccScaleSumE.scale_avgE
#print axioms LibAccScaleSumE.all_failE
