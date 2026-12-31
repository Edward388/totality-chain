/-
  ym/TailSum — T45, CL1-b3 (Band0, region of BandP, step 47m-15eu): **the tail of the sum of one variable, for any number of points**.
  In ym/OneRat the sum beyond w widths has at most 3 w s points.  The function there is at most 8 s²/n² at the point n, and 1/n² is compared with 1/(n (n + 1)), so the number of the points does not matter.
    tel    S n₀ (n₀ + j) ≤ 16 s² j for the sum S of j terms from n₀ on
    tl     **w S ≤ 24 s**
    ratio  the ratio of ym/OneRat for a longer sum with the same constants
  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.OneRat

namespace TailSum

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open YMChain (Pos)
open BlockSum (sN)
open LinkIntegral (pwR)
open SU2Char (cN)
open PeakSum (H cn H_mo)
open LinkSum (P P_0 P_f)
open PeakTwo (big small two)
open OneRat (cm kk size)

/-- the terms from n₀ on -/
def Tn (κ h : Q) (k n0 j : Nat) : Q := sN ratR (fun a => P κ k (ratR.mul (cN ratR (n0 + a)) h)) j

theorem split (κ h : Q) (k n0 : Nat) : ∀ j, H (P κ k) h (n0 + j) = ratR.add (H (P κ k) h n0) (Tn κ h k n0 j)
  | 0 => by
    show H (P κ k) h n0 = ratR.add (H (P κ k) h n0) ratR.zero
    generalize H (P κ k) h n0 = a
    lib_ring
  | j + 1 => by
    show ratR.add (H (P κ k) h (n0 + j)) (P κ k (ratR.mul (cN ratR (n0 + j)) h)) = ratR.add (H (P κ k) h n0) (ratR.add (Tn κ h k n0 j) (P κ k (ratR.mul (cN ratR (n0 + j)) h)))
    rw [split κ h k n0 j]
    generalize H (P κ k) h n0 = a
    generalize Tn κ h k n0 j = b
    generalize P κ k (ratR.mul (cN ratR (n0 + j)) h) = c
    lib_ring

theorem ps (n : Nat) (h : 1 ≤ n) : Pos ratR ratO (cN ratR n) := by
  obtain ⟨d, e⟩ := BasePlain.le_ex 1 n h
  rw [e, SU2Char.cN_add]
  refine HomPos.pos_ge _ (of_cert ratR ratO _ _ _ (cn d) ?_)
  show ratR.add (ratR.add (ratR.add ratR.one ratR.zero) (cN ratR d)) (ratR.neg ratR.one) = _
  generalize cN ratR d = x
  lib_ring

/-- the step in numbers -/
theorem stp (S p n0 N j c : Q) (N1 : Pos ratR ratO N) (n00 : ratO.le ratR.zero n0) (hN : N = ratR.add n0 j) (N2 : ratO.le ratR.one N)
    (ih : ratO.le (ratR.mul S (ratR.mul n0 N)) (ratR.mul (ratR.add c c) j)) (hp : ratO.le (ratR.mul p (ratR.mul N N)) c) (p0 : ratO.le ratR.zero p) :
    ratO.le (ratR.mul (ratR.add S p) (ratR.mul n0 (ratR.add ratR.one N))) (ratR.mul (ratR.add c c) (ratR.add ratR.one j)) := by
  refine B3Box.cancelN ratR ratO N _ _ N1 ?_
  have a := ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ RootLow.o1 N1.1) (to_sub ratR ratO _ _ ih)
  have b := ratO.mul_nonneg _ _ n00 (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ hp) (to_sub ratR ratO _ _ hp))
  have d := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ n00 (ratO.mul_nonneg _ _ p0 N1.1)) (to_sub ratR ratO _ _ N2)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ a b) d) ?_
  subst hN
  lib_ring

section
variable (K s : Nat) (h : Q) (h0 : ratO.le ratR.zero h) (hh : ratR.mul (ratR.mul (cN ratR K) (cN ratR s)) h = ratR.one)

include hh in
/-- k (n h)² s² = n² -/
theorem kn (n : Nat) : ratR.mul (ratR.mul (cN ratR (K * K)) (ratR.mul (ratR.mul (cN ratR n) h) (ratR.mul (cN ratR n) h))) (ratR.mul (cN ratR s) (cN ratR s)) = ratR.mul (cN ratR n) (cN ratR n) := by
  rw [cm]
  refine Eq.trans (b := ratR.mul (ratR.mul (cN ratR n) (cN ratR n)) (ratR.mul (ratR.mul (ratR.mul (cN ratR K) (cN ratR s)) h) (ratR.mul (ratR.mul (cN ratR K) (cN ratR s)) h))) (by
    generalize cN ratR n = a
    generalize cN ratR K = b
    generalize cN ratR s = c
    lib_ring) ?_
  rw [hh]
  generalize cN ratR n = a
  lib_ring

include hh in
/-- one term -/
theorem trm (κ : Q) (κ0 : ratO.le ratR.zero κ) (κ8 : ratO.le ratR.one (ratR.mul (cN ratR 8) κ)) (n : Nat) :
    ratO.le (ratR.mul (P κ (K * K) (ratR.mul (cN ratR n) h)) (ratR.mul (cN ratR n) (cN ratR n))) (ratR.mul (cN ratR 8) (ratR.mul (cN ratR s) (cN ratR s))) := by
  have q := small κ (ratR.mul (cN ratR n) h) κ0 (K * K)
  have p0 := P_0 κ (K * K) κ0 (ratR.mul (cN ratR n) h)
  have e := kn K s h hh n
  have v0 := ratO.mul_nonneg _ _ (cn (K * K)) (SphPos.sq0 (ratR.mul (cN ratR n) h))
  rw [← e]
  generalize P κ (K * K) (ratR.mul (cN ratR n) h) = p at q p0 ⊢
  have f : ratR.mul (cN ratR (K * K)) (ratR.mul κ (ratR.mul (ratR.mul (cN ratR n) h) (ratR.mul (cN ratR n) h))) = ratR.mul κ (ratR.mul (cN ratR (K * K)) (ratR.mul (ratR.mul (cN ratR n) h) (ratR.mul (cN ratR n) h))) := by
    generalize ratR.mul (ratR.mul (cN ratR n) h) (ratR.mul (cN ratR n) h) = v
    generalize cN ratR (K * K) = c
    lib_ring
  rw [f] at q
  generalize ratR.mul (cN ratR (K * K)) (ratR.mul (ratR.mul (cN ratR n) h) (ratR.mul (cN ratR n) h)) = v at q v0 ⊢
  have s0 := SphPos.sq0 (cN ratR s)
  have a := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ p0 v0) (to_sub ratR ratO _ _ κ8)
  have b := ratO.mul_nonneg _ _ (cn 8) (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ q) p0)
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ a b) s0) ?_
  generalize cN ratR 8 = c
  generalize cN ratR s = d
  lib_ring

include hh in
/-- **the sum, by 1/(n (n + 1))** -/
theorem tel (κ : Q) (κ0 : ratO.le ratR.zero κ) (κ8 : ratO.le ratR.one (ratR.mul (cN ratR 8) κ)) (n0 : Nat) (n1 : 1 ≤ n0) : ∀ j,
    ratO.le (ratR.mul (Tn κ h (K * K) n0 j) (ratR.mul (cN ratR n0) (cN ratR (n0 + j)))) (ratR.mul (ratR.add (ratR.mul (cN ratR 8) (ratR.mul (cN ratR s) (cN ratR s))) (ratR.mul (cN ratR 8) (ratR.mul (cN ratR s) (cN ratR s)))) (cN ratR j))
  | 0 => R2aAbs.leq ratR ratO _ _ (by
      show ratR.mul ratR.zero (ratR.mul (cN ratR n0) (cN ratR (n0 + 0))) = ratR.mul _ ratR.zero
      generalize ratR.mul (cN ratR n0) (cN ratR (n0 + 0)) = a
      generalize ratR.mul (cN ratR 8) (ratR.mul (cN ratR s) (cN ratR s)) = b
      lib_ring)
  | j + 1 => by
    have p1 := ps (n0 + j) (Nat.le_trans n1 (Nat.le_add_right _ _))
    have p2 : ratO.le ratR.one (cN ratR (n0 + j)) := by
      obtain ⟨d, e⟩ := BasePlain.le_ex 1 (n0 + j) (Nat.le_trans n1 (Nat.le_add_right _ _))
      rw [e, SU2Char.cN_add]
      refine of_cert ratR ratO _ _ _ (cn d) ?_
      show ratR.add (ratR.add (ratR.add ratR.one ratR.zero) (cN ratR d)) (ratR.neg ratR.one) = _
      generalize cN ratR d = x
      lib_ring
    exact stp (Tn κ h (K * K) n0 j) (P κ (K * K) (ratR.mul (cN ratR (n0 + j)) h)) (cN ratR n0) (cN ratR (n0 + j)) (cN ratR j) _ p1 (cn n0) (SU2Char.cN_add ratR n0 j) p2 (tel κ κ0 κ8 n0 n1 j)
      (trm K s h hh κ κ0 κ8 (n0 + j)) (P_0 κ (K * K) κ0 _)

include hh in
/-- **the part beyond w widths** -/
theorem tl (κ : Q) (κ0 : ratO.le ratR.zero κ) (κ8 : ratO.le ratR.one (ratR.mul (cN ratR 8) κ)) (w : Nat) (w1 : 1 ≤ w) (s1 : 1 ≤ s) (j : Nat) :
    ratO.le (ratR.mul (cN ratR w) (Tn κ h (K * K) (w * s) j)) (ratR.mul (cN ratR 24) (cN ratR s)) := by
  have n1 : 1 ≤ w * s := Nat.mul_le_mul w1 s1
  have t := tel K s h hh κ κ0 κ8 (w * s) n1 j
  have p1 := ps (w * s + j) (Nat.le_trans n1 (Nat.le_add_right _ _))
  have c0 := ratO.mul_nonneg _ _ (cn 8) (SphPos.sq0 (cN ratR s))
  refine B3Box.cancelN ratR ratO (cN ratR s) _ _ (ps s s1) (B3Box.cancelN ratR ratO (cN ratR (w * s + j)) _ _ p1 ?_)
  have e24 : cN ratR 24 = ratR.add (ratR.add (cN ratR 8) (cN ratR 8)) (cN ratR 8) := by
    rw [← SU2Char.cN_add, ← SU2Char.cN_add]
  have a := ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ c0 c0) (cn (w * s))
  have b := ratO.mul_nonneg _ _ c0 p1.1
  rw [e24]
  rw [SU2Char.cN_add ratR (w * s) j] at t b ⊢
  rw [cm w s] at t a b ⊢
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ t) a) b) ?_
  generalize Tn κ h (K * K) (w * s) j = x
  generalize cN ratR 8 = c
  generalize cN ratR w = y
  generalize cN ratR s = z
  generalize cN ratR j = u
  lib_ring

include h0 hh in
/-- **the ratio of the two sums**, times w -/
theorem ratio (κ1 κ2 ε T : Q) (κ0 : ratO.le ratR.zero κ1) (κ8 : ratO.le ratR.one (ratR.mul (cN ratR 8) κ1)) (κ12 : ratO.le κ1 κ2) (κ21 : ratO.le (ratR.add κ2 κ2) ratR.one) (K1 : 1 ≤ K) (w j : Nat) (w1 : 1 ≤ w) (s1 : 1 ≤ s)
    (hT : ∀ a, a < w * s → ratO.le (ratR.mul (ratR.mul (cN ratR a) h) (ratR.mul (cN ratR a) h)) T) (hε : ratO.le (pwR ratR (ratR.add ratR.one (ratR.mul (ratR.add κ2 (ratR.neg κ1)) T)) (K * K)) (ratR.add ratR.one ε)) :
    ratO.le (ratR.mul (cN ratR w) (H (P κ1 (K * K)) h (w * s + j))) (ratR.mul (ratR.add (ratR.mul (cN ratR w) (ratR.add ratR.one ε)) (cN ratR 48)) (H (P κ2 (K * K)) h (w * s))) := by
  have k0 := ratO.le_trans _ _ _ κ0 κ12
  have a := two κ1 κ2 T h κ0 κ12 (K * K) (w * s) hT
  have b := split κ1 h (K * K) (w * s) j
  have c := tl K s h hh κ1 κ0 κ8 w w1 s1 j
  have d := size K s h h0 hh κ2 k0 κ21 K1
  obtain ⟨r, hr⟩ := BasePlain.le_ex _ _ (Nat.le_trans (Nat.le_of_eq (Nat.one_mul s).symm) (Nat.mul_le_mul w1 (Nat.le_refl s)))
  have m := H_mo (P κ2 (K * K)) h (P_0 κ2 (K * K) k0) s r
  rw [← hr] at m
  have H0 : ratO.le ratR.zero (H (P κ2 (K * K)) h (w * s)) := LinkSum.sN_0 _ (fun _ => P_0 κ2 (K * K) k0 _) _
  have w0 := cn w
  have t48 : cN ratR 48 = ratR.add (cN ratR 24) (cN ratR 24) := SU2Char.cN_add ratR 24 24
  rw [t48]
  have a' := ratO.mul_nonneg _ _ w0 (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a) (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ hε) H0))
  have m' := to_sub ratR ratO _ _ m
  have d' := ratO.mul_nonneg _ _ (cn 24) (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ d) (nn_add ratR ratO _ _ m' m'))
  rw [b]
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a' (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ c) d')) ?_
  generalize H (P κ2 (K * K)) h (w * s) = x1
  generalize H (P κ2 (K * K)) h s = x2
  generalize H (P κ1 (K * K)) h (w * s) = x3
  generalize Tn κ1 h (K * K) (w * s) j = x5
  generalize pwR ratR (ratR.add ratR.one (ratR.mul (ratR.add κ2 (ratR.neg κ1)) T)) (K * K) = x6
  generalize cN ratR w = y1
  generalize cN ratR 24 = y3
  generalize cN ratR s = y4
  lib_ring

end

end TailSum
#print axioms TailSum.split
#print axioms TailSum.ps
#print axioms TailSum.stp
#print axioms TailSum.kn
#print axioms TailSum.trm
#print axioms TailSum.tel
#print axioms TailSum.tl
#print axioms TailSum.ratio
