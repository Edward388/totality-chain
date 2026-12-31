/-
  lib/acc/AccScaleSumRm.lean — T46 shared library, P vs NP cell 5' (round 1036, wall W60d3: hash averaging with a
  fixed separating part and removed inputs). AccScaleSum.all_fail with two extra terms, the counting core of CGPT
  Lemma 16 (original read, cgpt.txt 696-800): if at every scale K0 2^j (j < J) and every hash member X,
  |X| + 1 <= C (bad gates + A0 + 2) + |X ∩ E|, then n K0 J <= 4 C K0 W + 2 (A0 + 2) C M + |E| K0 J, M = n! + 1.
  A0 is a separating part that does not depend on X (gates of large degree; AccScaleSumE of round 462 covers this
  constant alone), E the inputs whose X-copies are removed (inputs of gates of intermediate degree), which depends on
  X. sumXE: the sum of |X ∩ E| over the family is |E| M K.
    sumXE, scale_avgR, all_failR
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccScaleSum
namespace LibAccScaleSumRm
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashSum (gsum_swap gsum_add fact)
open LibAccHashCnt (ind gsum_const one_cnt)
open LibAccHashAvg (gsum_le gsum_mul cX pX bad_le swap3 inX sumX sumP gsum_zero)
open LibAccGeoCut (wsum wsum_one geo pow2_add)
open LibAccScaleSum (bad sB sB_le_one sB_le_pairs pX_le_sq Sc wsum_add wsum_mul wsum_gsum wsum_pow wsum_mono_lt
  wsum_congr_lt wsum_c pow2_pos)

/-- **Size of X inside E, summed over the family:** |E| M K. -/
theorem sumXE (m K n : Nat) (hK : K ≤ m + 1) (E : Nat → Bool) :
    gsum (fun a => gsum (fun b => cX (fun j => E j && inX m K a b j) n) (m + 1)) (m + 1) = cX E n * ((m + 1) * K) := by
  show gsum (fun a => gsum (fun b => gsum (fun j => ind (E j && inX m K a b j)) n) (m + 1)) (m + 1) = _
  rw [swap3 (fun a b j => ind (E j && inX m K a b j)) (m + 1) n,
    gsum_congr (fun j => gsum (fun a => gsum (fun b => ind (E j && inX m K a b j)) (m + 1)) (m + 1))
      (fun j => ((m + 1) * K) * ind (E j)) n (fun j _ => by
        cases E j with
        | false =>
          show gsum (fun a => gsum (fun b => ind false) (m + 1)) (m + 1) = (m + 1) * K * 0
          rw [Nat.mul_zero]
          exact (gsum_congr _ (fun _ => 0) (m + 1) (fun a _ => gsum_zero (m + 1))).trans (gsum_zero (m + 1))
        | true =>
          show gsum (fun a => gsum (fun b => ind (inX m K a b j)) (m + 1)) (m + 1) = (m + 1) * K * 1
          rw [Nat.mul_one]
          exact one_cnt m K j hK),
    gsum_mul]
  exact Nat.mul_comm _ _

/-- **One scale with a fixed separating part A0 and removed inputs E.** -/
theorem scale_avgR (Ns : Nat → Nat → Bool) (E : Nat → Bool) (r n K C A0 : Nat) (hK : K ≤ fact n + 1)
    (hF : ∀ a b, a < fact n + 1 → b < fact n + 1 → cX (inX (fact n) K a b) n + 1 ≤
      C * (Sc Ns r n K a b + A0 + 2) + cX (fun j => E j && inX (fact n) K a b j) n) :
    n * ((fact n + 1) * K) + (fact n + 1) * (fact n + 1)
      ≤ C * gsum (fun i => sB (Ns i) n K) r + (A0 + 2) * C * ((fact n + 1) * (fact n + 1)) +
        cX E n * ((fact n + 1) * K) := by
  have s1 := gsum_le _ _ (fact n + 1) (fun a ha => gsum_le _ _ (fact n + 1) (fun b hb => hF a b ha hb))
  rw [gsum_congr _ (fun a => gsum (fun b => cX (inX (fact n) K a b) n) (fact n + 1) + (fact n + 1) * 1) (fact n + 1)
      (fun a _ => by rw [gsum_add, gsum_const]), gsum_add, sumX (fact n) K n hK, gsum_const] at s1
  refine Nat.le_trans (Nat.le_of_eq (by rw [Nat.mul_one])) (Nat.le_trans s1 (Nat.le_of_eq ?_))
  rw [gsum_congr _ (fun a => (C * gsum (fun b => Sc Ns r n K a b) (fact n + 1) + (fact n + 1) * (C * (A0 + 2))) +
      gsum (fun b => cX (fun j => E j && inX (fact n) K a b j) n) (fact n + 1)) (fact n + 1)
      (fun a _ => by
        rw [gsum_congr _ (fun b => (C * Sc Ns r n K a b + C * (A0 + 2)) + cX (fun j => E j && inX (fact n) K a b j) n)
            (fact n + 1) (fun b _ => by
              show C * (Sc Ns r n K a b + A0 + 2) + _ = _
              rw [show Sc Ns r n K a b + A0 + 2 = Sc Ns r n K a b + (A0 + 2) by lib_nat, Nat.mul_add C _ (A0 + 2)]),
          gsum_add, gsum_add, gsum_mul, gsum_const]),
    gsum_add, gsum_add, gsum_mul, gsum_const, sumXE (fact n) K n hK E]
  have sw : gsum (fun a => gsum (fun b => Sc Ns r n K a b) (fact n + 1)) (fact n + 1) = gsum (fun i => sB (Ns i) n K) r :=
    swap3 (fun a b i => ind (bad (Ns i) (inX (fact n) K a b) n)) (fact n + 1) r
  rw [sw]
  generalize gsum (fun i => sB (Ns i) n K) r = G
  generalize fact n + 1 = M
  generalize cX E n = e
  lib_nat

/-- **All scales failing, with a fixed part A0 of the separating set and removed inputs E (e = |E|).** -/
theorem all_failR (Ns : Nat → Nat → Bool) (E : Nat → Bool) (r n K0 J C A0 : Nat)
    (hK : ∀ j, j < J → K0 * 2 ^ j ≤ fact n + 1)
    (hF : ∀ j, j < J → ∀ a b, a < fact n + 1 → b < fact n + 1 →
      cX (inX (fact n) (K0 * 2 ^ j) a b) n + 1 ≤
        C * (Sc Ns r n (K0 * 2 ^ j) a b + A0 + 2) + cX (fun i => E i && inX (fact n) (K0 * 2 ^ j) a b i) n) :
    n * K0 * J ≤ 4 * C * K0 * gsum (fun i => cX (Ns i) n) r + 2 * (A0 + 2) * C * (fact n + 1) + cX E n * K0 * J := by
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
  have per : ∀ j, j < J → n * (M * (K0 * 2 ^ j)) + M * M ≤
      (C * gsum (fun i => s i j) r + (A0 + 2) * C * (M * M)) + cX E n * (M * (K0 * 2 ^ j)) := by
    intro j hj
    have e : gsum (fun i => s i j) r = gsum (fun i => sB (Ns i) n (K0 * 2 ^ j)) r := by
      apply gsum_congr
      intro i _
      show cond (Nat.blt j J) _ 0 = _
      rw [LibAccSignQ.blt_lt hj]; rfl
    rw [e]
    exact scale_avgR Ns E r n (K0 * 2 ^ j) C A0 (hK j hj) (hF j hj)
  have tot := wsum_mono_lt _ _ J per
  rw [wsum_add (fun j => n * (M * (K0 * 2 ^ j))) (fun _ => M * M) J,
    wsum_add (fun j => C * gsum (fun i => s i j) r + (A0 + 2) * C * (M * M)) (fun j => cX E n * (M * (K0 * 2 ^ j))) J,
    wsum_add (fun j => C * gsum (fun i => s i j) r) (fun _ => (A0 + 2) * C * (M * M)) J,
    wsum_mul C (fun j => gsum (fun i => s i j) r) J, wsum_gsum s r J, wsum_c ((A0 + 2) * C * (M * M)) J,
    wsum_congr_lt (fun j => n * (M * (K0 * 2 ^ j))) (fun j => (n * M * K0) * 2 ^ j) J (fun j _ => by lib_nat),
    wsum_congr_lt (fun j => cX E n * (M * (K0 * 2 ^ j))) (fun j => (cX E n * M * K0) * 2 ^ j) J (fun j _ => by lib_nat),
    wsum_mul (n * M * K0) (fun j => 2 ^ j) J, wsum_mul (cX E n * M * K0) (fun j => 2 ^ j) J, wsum_pow] at tot
  have g2 := gsum_le _ _ r (fun i _ => hg i)
  have w1 := wsum_one J
  have bound : n * M * K0 * (J * 2 ^ J) ≤
      (4 * C * K0 * gsum (fun i => cX (Ns i) n) r + 2 * (A0 + 2) * C * M + cX E n * K0 * J) * (M * 2 ^ J) := by
    have t1 := Nat.le_trans (Nat.le_add_right _ _) tot
    refine Nat.le_trans t1 ?_
    have g3 : C * gsum (fun i => wsum (s i) J) r ≤ C * (4 * M * K0 * 2 ^ J * gsum (fun i => cX (Ns i) n) r) := by
      refine Nat.mul_le_mul_left C (Nat.le_trans g2 (Nat.le_of_eq ?_))
      rw [← gsum_mul]
      apply gsum_congr
      intro i _
      generalize cX (Ns i) n = d
      lib_nat
    have g4 : (A0 + 2) * C * (M * M) * wsum (fun _ => 1) J ≤ (A0 + 2) * C * (M * M) * (2 * 2 ^ J) :=
      Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_add_right _ 2) w1)
    refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add g3 g4) _) (Nat.le_of_eq ?_)
    generalize gsum (fun i => cX (Ns i) n) r = Wt
    generalize cX E n = e
    generalize 2 ^ J = p
    lib_nat
  have pos : 0 < M * 2 ^ J := Nat.mul_pos (Nat.succ_pos _) (pow2_pos J)
  refine Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.le_of_eq ?_) bound) pos
  generalize 2 ^ J = p
  lib_nat

end LibAccScaleSumRm

#print axioms LibAccScaleSumRm.sumXE
#print axioms LibAccScaleSumRm.scale_avgR
#print axioms LibAccScaleSumRm.all_failR
