/-
  ym/OneRat — T45, CL1-b3 (Band0, region of BandP, step 47m-15eh): **the ratio of the sums of one variable**.
  The scales: the power is k = K², the points have the distance h = 1/(K s), so that s points cover the width 1/K of the function, and w s points cover w times the width.
    size     **s ≤ 2 H(s)**: the sum is of the size of the number of points in the width
    tl       **w times the part of the sum beyond w widths is at most 24 s**, for at most 3 w s points
    ratio    so H for κ₁ over all points is at most (1 + ε + 48/w) times H for κ₂ over the first w s points
    low      and L = 2 H₂ − 2 is at least (1 − 4/s) of 2 H₂
  Here 1/8 ≤ κ₁ ≤ κ₂ ≤ 1/2 and ε bounds the change of κ.  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.PeakTwo

namespace OneRat

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open LinkIntegral (pwR)
open SU2Char (cN)
open PeakSum (H cn H_mo)
open LinkSum (P P_0 P_f)
open PeakTwo (big small two tail)

theorem cm (a b : Nat) : cN ratR (a * b) = ratR.mul (cN ratR a) (cN ratR b) := SU2CharExp.cN_mul ratR a b

theorem one_kk (K : Nat) (K1 : 1 ≤ K) : ratO.le ratR.one (cN ratR (K * K)) := by
  obtain ⟨d, e⟩ := BasePlain.le_ex 1 (K * K) (Nat.mul_le_mul K1 K1)
  rw [e, SU2Char.cN_add]
  refine of_cert ratR ratO _ _ _ (cn d) ?_
  show ratR.add (ratR.add (ratR.add ratR.one ratR.zero) (cN ratR d)) (ratR.neg ratR.one) = _
  generalize cN ratR d = x
  lib_ring

section
variable (K s : Nat) (h : Q) (h0 : ratO.le ratR.zero h) (hh : ratR.mul (ratR.mul (cN ratR K) (cN ratR s)) h = ratR.one)

include hh in
/-- k (w s h)² = w² -/
theorem kk (w : Nat) : ratR.mul (cN ratR (K * K)) (ratR.mul (ratR.mul (cN ratR (w * s)) h) (ratR.mul (cN ratR (w * s)) h)) = ratR.mul (cN ratR w) (cN ratR w) := by
  rw [cm, cm]
  refine Eq.trans (b := ratR.mul (ratR.mul (cN ratR w) (cN ratR w)) (ratR.mul (ratR.mul (ratR.mul (cN ratR K) (cN ratR s)) h) (ratR.mul (ratR.mul (cN ratR K) (cN ratR s)) h))) (by
    generalize cN ratR w = a
    generalize cN ratR K = b
    generalize cN ratR s = c
    lib_ring) ?_
  rw [hh]
  generalize cN ratR w = a
  lib_ring

include h0 hh in
/-- **the size of the sum** -/
theorem size (κ : Q) (κ0 : ratO.le ratR.zero κ) (κ1 : ratO.le (ratR.add κ κ) ratR.one) (K1 : 1 ≤ K) : ratO.le (cN ratR s) (ratR.add (H (P κ (K * K)) h s) (H (P κ (K * K)) h s)) := by
  have e := kk K s h hh 1
  have e1 : cN ratR 1 = ratR.one := by
    show ratR.add ratR.one ratR.zero = ratR.one
    lib_ring
  rw [Nat.one_mul, e1, ratR.one_mul] at e
  have v0 := SphPos.sq0 (ratR.mul (cN ratR s) h)
  have c1 : ratO.le ratR.one (cN ratR (K * K)) := one_kk K K1
  have b := big κ h κ0 h0 (K * K) s (by
    -- κ v² ≤ κ k v² = κ ≤ 1
    generalize ratR.mul (ratR.mul (cN ratR s) h) (ratR.mul (cN ratR s) h) = v at e v0 ⊢
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ κ1) κ0) (ratO.mul_nonneg _ _ κ0 (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ c1) v0))) ?_
    refine Eq.trans (b := ratR.add (ratR.add ratR.one (ratR.neg κ)) (ratR.mul κ (ratR.add (ratR.mul (cN ratR (K * K)) v) (ratR.neg v)))) ?_ ?_
    · rw [e]
      lib_ring
    · generalize cN ratR (K * K) = c
      lib_ring)
  generalize ratR.mul (ratR.mul (cN ratR s) h) (ratR.mul (cN ratR s) h) = v at e b
  have f : ratR.mul (cN ratR (K * K)) (ratR.mul κ v) = κ := Eq.trans (b := ratR.mul κ (ratR.mul (cN ratR (K * K)) v)) (by
    generalize cN ratR (K * K) = c
    lib_ring) (by rw [e, ratR.mul_comm, ratR.one_mul])
  rw [f] at b
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ b) (to_sub ratR ratO _ _ b)) (ratO.mul_nonneg _ _ (cn s) (to_sub ratR ratO _ _ κ1))) ?_
  generalize H (P κ (K * K)) h s = a
  generalize cN ratR s = c
  lib_ring

include hh in
/-- **the part beyond w widths** -/
theorem tl (κ : Q) (κ0 : ratO.le ratR.zero κ) (κ8 : ratO.le ratR.one (ratR.mul (cN ratR 8) κ)) (w j : Nat) (hj : j ≤ 3 * (w * s)) :
    ratO.le (ratR.mul (cN ratR w) (ratR.mul (cN ratR j) (P κ (K * K) (ratR.mul (cN ratR (w * s)) h)))) (ratR.mul (cN ratR 24) (cN ratR s)) := by
  have q := small κ (ratR.mul (cN ratR (w * s)) h) κ0 (K * K)
  have p0 := P_0 κ (K * K) κ0 (ratR.mul (cN ratR (w * s)) h)
  have e := kk K s h hh w
  generalize P κ (K * K) (ratR.mul (cN ratR (w * s)) h) = p at q p0 ⊢
  generalize ratR.mul (ratR.mul (cN ratR (w * s)) h) (ratR.mul (cN ratR (w * s)) h) = v at e q
  have f : ratR.mul (cN ratR (K * K)) (ratR.mul κ v) = ratR.mul κ (ratR.mul (cN ratR w) (cN ratR w)) := by
    rw [← e]
    generalize cN ratR (K * K) = c
    lib_ring
  rw [f] at q
  -- p w² ≤ 8 p κ w² ≤ 8
  have w0 := cn w
  have s0 := cn s
  have a := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ p0 (ratO.mul_nonneg _ _ w0 w0)) (to_sub ratR ratO _ _ κ8)
  have b := ratO.mul_nonneg _ _ (cn 8) (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ q) p0)
  have pw : ratO.le (ratR.mul p (ratR.mul (cN ratR w) (cN ratR w))) (cN ratR 8) := by
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a b) ?_
    generalize cN ratR 8 = c
    generalize cN ratR w = d
    lib_ring
  have cj : ratO.le (cN ratR j) (ratR.mul (cN ratR 3) (ratR.mul (cN ratR w) (cN ratR s))) := by
    rw [← cm, ← cm]
    exact SU2CharExp.cN_mono ratR ratO RootLow.o1 _ _ hj
  have t24 : cN ratR 24 = ratR.mul (cN ratR 3) (cN ratR 8) := cm 3 8
  rw [t24]
  have x := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ w0 p0) (to_sub ratR ratO _ _ cj)
  have y := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (cn 3) s0) (to_sub ratR ratO _ _ pw)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ x y) ?_
  generalize cN ratR 8 = c
  generalize cN ratR 3 = z
  generalize cN ratR w = d
  generalize cN ratR j = g
  generalize cN ratR s = r
  lib_ring

include h0 hh in
/-- **the ratio of the two sums**, times w -/
theorem ratio (κ1 κ2 ε T : Q) (κ0 : ratO.le ratR.zero κ1) (κ8 : ratO.le ratR.one (ratR.mul (cN ratR 8) κ1)) (κ12 : ratO.le κ1 κ2) (κ21 : ratO.le (ratR.add κ2 κ2) ratR.one) (K1 : 1 ≤ K) (w j : Nat) (w1 : 1 ≤ w) (hj : j ≤ 3 * (w * s))
    (hT : ∀ a, a < w * s → ratO.le (ratR.mul (ratR.mul (cN ratR a) h) (ratR.mul (cN ratR a) h)) T) (hε : ratO.le (pwR ratR (ratR.add ratR.one (ratR.mul (ratR.add κ2 (ratR.neg κ1)) T)) (K * K)) (ratR.add ratR.one ε)) :
    ratO.le (ratR.mul (cN ratR w) (H (P κ1 (K * K)) h (w * s + j))) (ratR.mul (ratR.add (ratR.mul (cN ratR w) (ratR.add ratR.one ε)) (cN ratR 48)) (H (P κ2 (K * K)) h (w * s))) := by
  have k0 := ratO.le_trans _ _ _ κ0 κ12
  have a := two κ1 κ2 T h κ0 κ12 (K * K) (w * s) hT
  have b := tail κ1 h κ0 h0 (K * K) (w * s) j
  have c := tl K s h hh κ1 κ0 κ8 w j hj
  have d := size K s h h0 hh κ2 k0 κ21 K1
  obtain ⟨r, hr⟩ := BasePlain.le_ex _ _ (Nat.le_trans (Nat.le_of_eq (Nat.one_mul s).symm) (Nat.mul_le_mul w1 (Nat.le_refl s)))
  have m := H_mo (P κ2 (K * K)) h (P_0 κ2 (K * K) k0) s r
  rw [← hr] at m
  have H0 : ratO.le ratR.zero (H (P κ2 (K * K)) h (w * s)) := LinkSum.sN_0 _ (fun _ => P_0 κ2 (K * K) k0 _) _
  have w0 := cn w
  have t48 : cN ratR 48 = ratR.add (cN ratR 24) (cN ratR 24) := SU2Char.cN_add ratR 24 24
  rw [t48]
  have a' := ratO.mul_nonneg _ _ w0 (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a) (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ hε) H0))
  have b' := ratO.mul_nonneg _ _ w0 (to_sub ratR ratO _ _ b)
  have m' := to_sub ratR ratO _ _ m
  have d' := ratO.mul_nonneg _ _ (cn 24) (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ d) (nn_add ratR ratO _ _ m' m'))
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ a' b') (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ c) d')) ?_
  generalize H (P κ2 (K * K)) h (w * s) = x1
  generalize H (P κ2 (K * K)) h s = x2
  generalize H (P κ1 (K * K)) h (w * s) = x3
  generalize H (P κ1 (K * K)) h (w * s + j) = x4
  generalize P κ1 (K * K) (ratR.mul (cN ratR (w * s)) h) = x5
  generalize pwR ratR (ratR.add ratR.one (ratR.mul (ratR.add κ2 (ratR.neg κ1)) T)) (K * K) = x6
  generalize cN ratR w = y1
  generalize cN ratR j = y2
  generalize cN ratR 24 = y3
  generalize cN ratR s = y4
  lib_ring

include h0 hh in
/-- **the lower sum**, times s -/
theorem low (κ : Q) (κ0 : ratO.le ratR.zero κ) (κ1 : ratO.le (ratR.add κ κ) ratR.one) (K1 : 1 ≤ K) (w : Nat) (w1 : 1 ≤ w) :
    ratO.le (ratR.add (cN ratR s) (cN ratR s)) (ratR.mul (cN ratR 4) (H (P κ (K * K)) h (w * s))) := by
  have d := size K s h h0 hh κ κ0 κ1 K1
  obtain ⟨r, hr⟩ := BasePlain.le_ex _ _ (Nat.le_trans (Nat.le_of_eq (Nat.one_mul s).symm) (Nat.mul_le_mul w1 (Nat.le_refl s)))
  have m := H_mo (P κ (K * K)) h (P_0 κ (K * K) κ0) s r
  rw [← hr] at m
  have t4 : cN ratR 4 = ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one) := by
    show ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero))) = _
    lib_ring
  rw [t4]
  have m' := to_sub ratR ratO _ _ m
  have d' := to_sub ratR ratO _ _ d
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ d' d') (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ m' m') (nn_add ratR ratO _ _ m' m'))) ?_
  generalize H (P κ (K * K)) h (w * s) = x1
  generalize H (P κ (K * K)) h s = x2
  generalize cN ratR s = y
  lib_ring
end

end OneRat
#print axioms OneRat.cm
#print axioms OneRat.one_kk
#print axioms OneRat.kk
#print axioms OneRat.size
#print axioms OneRat.tl
#print axioms OneRat.ratio
#print axioms OneRat.low
