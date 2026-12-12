/-
  lib/CsAltTwo.lean — T46 shared library: alternating bounds for the cosine on 0 ≤ x ≤ 2
  (ordered field, 1 ≠ 0; the terms x^{2k+2}/(2k+2)! decrease there).
    sgn_even, sgn_odd       (−1)^{2i} = 1, (−1)^{2i+1} = −1
    cs_front                cs x (n + 1) = 1 − alt a n,  a_k = x^{2k+2}/(2k+2)!
    cs_alt_lower            cs x (2i + 2) ≤ cs x (2i + 2 + j)
    cs_alt_upper            cs x (2i + 1 + j) ≤ cs x (2i + 1)
    cs_lim_lower2, cs_lim_upper2'   limits: cs x (2i + 2) − e ≤ C ≤ cs x (2i + 1) + e
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SnLowerOneTwo
import lib.CsMono
import lib.CsSnNearZero
import lib.SConvSubseq

namespace LibCsAltTwo
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibMetricTop LibSeqCont LibExpCauchy LibSConvPoly LibExpBound
  LibLeibnizTest LibSinCosSeries LibSnLowerOneTwo

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

theorem sgn_even : ∀ i, LibLeibnizTest.sgn K (2 * i) = K.one
  | 0 => rfl
  | i + 1 => by
    show K.neg (K.neg (LibLeibnizTest.sgn K (2 * i))) = K.one
    rw [sgn_even i]; lib_ring

theorem sgn_odd (i : Nat) : LibLeibnizTest.sgn K (2 * i + 1) = K.neg K.one := by
  show K.neg (LibLeibnizTest.sgn K (2 * i)) = K.neg K.one
  rw [LibCsAltTwo.sgn_even K i]

theorem cs_front (x : R) (n : Nat) :
    cs K P F x (n + 1) = sub K K.one (alt K (fun k => et K P F x (2 * k + 2)) n) := by
  rw [LibCsSnNearZero.cs_split K P F x n, LibCsMono.fsum_neg_sgn K (fun k => et K P F x (2 * k + 2)) n]
  show _ = sub K K.one (fsum K (fun k => K.mul (sgn K k) (et K P F x (2 * k + 2))) n)
  unfold sub; lib_ring

include h10 in
theorem a_dec {x : R} (hx0 : P.nn x) (hx2 : le K P x (two K)) (k : Nat) :
    le K P (et K P F x (2 * (k + 1) + 2)) (et K P F x (2 * k + 2)) :=
  et_dec_two K P F h10 hx0 hx2 (2 * k + 1)

theorem shift (x : R) (n j : Nat) :
    cs K P F x (n + j + 1) = K.add (cs K P F x (n + 1)) (K.neg (K.mul (sgn K n) (tail K (fun k => et K P F x (2 * k + 2)) n j))) := by
  rw [cs_front K P F x (n + j), cs_front K P F x n, alt_shift K (fun k => et K P F x (2 * k + 2)) j n]
  unfold sub; lib_ring

include h10 in
theorem tb {x : R} (hx0 : P.nn x) (hx2 : le K P x (two K)) (n j : Nat) :
    P.nn (tail K (fun k => et K P F x (2 * k + 2)) n j) ∧ le K P (tail K (fun k => et K P F x (2 * k + 2)) n j) (et K P F x (2 * n + 2)) :=
  tail_bound K P (fun k => et K P F x (2 * k + 2)) (fun k => LibExpMono.et_nn K P F h10 hx0 (2 * k + 2))
    (fun k => a_dec K P F h10 hx0 hx2 k) j n

include h10 in
theorem cs_alt_lower {x : R} (hx0 : P.nn x) (hx2 : le K P x (two K)) (i j : Nat) :
    le K P (cs K P F x (2 * i + 1 + 1)) (cs K P F x (2 * i + 1 + j + 1)) := by
  rw [shift K P F x (2 * i + 1) j, LibCsAltTwo.sgn_odd K i]
  show P.nn (sub K (K.add (cs K P F x (2 * i + 1 + 1)) (K.neg (K.mul (K.neg K.one) (tail K (fun k => et K P F x (2 * k + 2)) (2 * i + 1) j))))
    (cs K P F x (2 * i + 1 + 1)))
  rw [show sub K (K.add (cs K P F x (2 * i + 1 + 1)) (K.neg (K.mul (K.neg K.one) (tail K (fun k => et K P F x (2 * k + 2)) (2 * i + 1) j))))
    (cs K P F x (2 * i + 1 + 1)) = tail K (fun k => et K P F x (2 * k + 2)) (2 * i + 1) j by unfold sub; lib_ring]
  exact (tb K P F h10 hx0 hx2 (2 * i + 1) j).1

include h10 in
theorem cs_alt_upper {x : R} (hx0 : P.nn x) (hx2 : le K P x (two K)) (i j : Nat) :
    le K P (cs K P F x (2 * i + j + 1)) (cs K P F x (2 * i + 1)) := by
  rw [shift K P F x (2 * i) j, LibCsAltTwo.sgn_even K i]
  show P.nn (sub K (cs K P F x (2 * i + 1)) (K.add (cs K P F x (2 * i + 1)) (K.neg (K.mul K.one (tail K (fun k => et K P F x (2 * k + 2)) (2 * i) j)))))
  rw [show sub K (cs K P F x (2 * i + 1)) (K.add (cs K P F x (2 * i + 1)) (K.neg (K.mul K.one (tail K (fun k => et K P F x (2 * k + 2)) (2 * i) j))))
    = tail K (fun k => et K P F x (2 * k + 2)) (2 * i) j by unfold sub; lib_ring]
  exact (tb K P F h10 hx0 hx2 (2 * i) j).1

include h10 in
/-- **Lower bound for the cosine limit on [0, 2].** -/
theorem cs_lim_lower2 {x C : R} (hx0 : P.nn x) (hx2 : le K P x (two K)) (hC : SConv K P (kSp K P) (cs K P F x) C) (i : Nat) :
    ∀ e, PosE K P e → le K P (sub K (cs K P F x (2 * i + 1 + 1)) e) C :=
  LibExpLimBound.lim_ge K P (a := fun n => cs K P F x (n + (2 * i + 2)))
    (fun j => by
      have t := cs_alt_lower K P F h10 hx0 hx2 i j
      rw [show 2 * i + 1 + j + 1 = j + (2 * i + 2) by lib_nat] at t
      exact t)
    (LibSConvSubseq.sconv_shift K P (kSp K P) (2 * i + 2) hC)

include h10 in
/-- **Upper bound for the cosine limit on [0, 2].** -/
theorem cs_lim_upper2' {x C : R} (hx0 : P.nn x) (hx2 : le K P x (two K)) (hC : SConv K P (kSp K P) (cs K P F x) C) (i : Nat) :
    ∀ e, PosE K P e → le K P C (K.add (cs K P F x (2 * i + 1)) e) :=
  LibEsMonoPos.lim_le K P F (a := fun n => cs K P F x (n + (2 * i + 1))) (b := fun _ => cs K P F x (2 * i + 1))
    (fun j => by
      have t := cs_alt_upper K P F h10 hx0 hx2 i j
      rw [show 2 * i + j + 1 = j + (2 * i + 1) by lib_nat] at t
      exact t)
    (LibSConvSubseq.sconv_shift K P (kSp K P) (2 * i + 1) hC) (LibExpLimNearOne.sconv_const K P _)

end LibCsAltTwo

#print axioms LibCsAltTwo.sgn_even
#print axioms LibCsAltTwo.sgn_odd
#print axioms LibCsAltTwo.cs_front
#print axioms LibCsAltTwo.a_dec
#print axioms LibCsAltTwo.shift
#print axioms LibCsAltTwo.tb
#print axioms LibCsAltTwo.cs_alt_lower
#print axioms LibCsAltTwo.cs_alt_upper
#print axioms LibCsAltTwo.cs_lim_lower2
#print axioms LibCsAltTwo.cs_lim_upper2'
