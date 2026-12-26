/-
  lib/acc/AccScaleDTB2.lean — T46 shared library, P vs NP cell 5' (round 1393, all scales at any depth for b2).
  AccScaleDT.scaleDT for the second count bit: AccScaleSumRm.all_failR with constant 500 in place of 10, fed by the
  linear failure count AccSepLB2L.failDT_b2L. A MOD_6 circuit of any depth computing b2 on n inputs with thresholds per
  layer satisfies n K0 J <= 2000 K0 (total propagated reach) + 1000 (NBig + 2)(n! + 1) + |E| K0 J (scaleDT_b2).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccScaleDT
import lib.acc.AccSepLB2L
namespace LibAccScaleDTB2
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum)
open LibAccDep3Red (bv)
open LibAccDepGen (up)
open LibAccHashSum (fact)
open LibAccHashCnt (ind)
open LibAccHashAvg (cX inX)
open LibAccScaleSum (bad)
open LibAccFailDT (TLay tl tc Et)
open LibAccScaleDT (GNT GallT NBig fb_allT)
open LibAccSepLB2 (b2v)

/-- **All scales at any depth with thresholds, second count bit.** -/
theorem scaleDT_b2 (n r lo0 hi0 K0 J : Nat) (ab hb : Nat → Nat → Nat) (L : List TLay) (T : Nat → Bool)
    (hK : ∀ j, j < J → K0 * 2 ^ j ≤ fact n + 1)
    (hc : ∀ x, T (md 6 (gsum (up (tl L) (fun t => bv n ab hb t x)) r)) = b2v x n) :
    n * K0 * J ≤ 4 * 500 * K0 * gsum (fun k => cX (GallT n r lo0 hi0 ab L k) n) (tc r L + GNT r L) +
      2 * (NBig n r lo0 hi0 ab L + 2) * 500 * (fact n + 1) + cX (Et n r lo0 hi0 ab L) n * K0 * J :=
  LibAccScaleSumRm.all_failR (GallT n r lo0 hi0 ab L) (Et n r lo0 hi0 ab L) (tc r L + GNT r L) n K0 J 500
    (NBig n r lo0 hi0 ab L) hK
    (fun j _ a b _ _ => by
      have q := LibAccSepLB2L.failDT_b2L n r lo0 hi0 ab hb L T (inX (fact n) (K0 * 2 ^ j) a b) hc
      have f := fb_allT (fun i => inX (fact n) (K0 * 2 ^ j) a b i && !(Et n r lo0 hi0 ab L i)) (inX (fact n) (K0 * 2 ^ j) a b)
        n r lo0 hi0 ab hb L (fun i _ e => (LibAccDep3Fail.pj _ _ i e).1)
      have q2 := Nat.le_trans q (Nat.add_le_add_right (Nat.mul_le_mul_left 500 (Nat.add_le_add_right f 1)) _)
      show _ ≤ 500 * (gsum (fun i => ind (bad (GallT n r lo0 hi0 ab L i) (inX (fact n) (K0 * 2 ^ j) a b) n)) (tc r L + GNT r L)
        + NBig n r lo0 hi0 ab L + 2) + _
      generalize gsum (fun i => ind (bad (GallT n r lo0 hi0 ab L i) (inX (fact n) (K0 * 2 ^ j) a b) n)) (tc r L + GNT r L) = s at q2
      generalize cX (inX (fact n) (K0 * 2 ^ j) a b) n = c at q2
      generalize cX (fun i => Et n r lo0 hi0 ab L i && inX (fact n) (K0 * 2 ^ j) a b i) n = e at q2
      generalize NBig n r lo0 hi0 ab L = B at q2
      have e2 : 500 * (B + s + 1 + 1) + e = 500 * (s + B + 2) + e := by lib_nat
      rw [e2] at q2
      exact q2)

end LibAccScaleDTB2

#print axioms LibAccScaleDTB2.scaleDT_b2
