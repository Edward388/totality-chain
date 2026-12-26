/-
  ns/MidGap.lean — T37 goal G795cnB2-S5b (a gap for midpoint enstrophy, toward MidSmall): for an approximate
  Crank-Nicolson step a -> b (residual sum <= eps) whose midpoint m is a good state with E(m) <= c' nu^2, where
  StretchHalf c' holds (ns/TriadSqP: 540 c' <= 1),
      2 h nu E(m) <= 2 h nu E(a) + eps.
  It is ns/EnstStep3.step3 (h nu E(b) <= h nu E(a) + eps) plus midpoint convexity ns/MidConv.mid_enst
  (E(m) <= (E(a) + E(b))/2). So E(m) never lies strictly between E(a) + eps/(2 h nu) and c' nu^2: an approximate
  step from a small state has a small midpoint or one beyond c' nu^2, and MidSmall is the exclusion of the far branch.
    gap_alg      the arithmetic
    mid_gap      the statement
  Lean 4 core plus ns/MidConv, ns/E0Bound. Proofs by hand.
-/
import ns.MidConv
import ns.E0Bound

namespace MidGap
open LibRat LibRing GalerkinQ GalerkinCN FlatV Open.NS

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **The arithmetic: from step3 and convexity.** -/
theorem gap_alg (c Ea Eb Em eps : Q) (e : M (A ratR.one ratR.one) halfQ = ratR.one) (hc : ratPos.nn c)
    (s3 : ratPos.nn (A (A (M c Ea) eps) (N (M c Eb))))
    (mc : ratPos.nn (A (M halfQ (A Ea Eb)) (N Em))) :
    ratPos.nn (A (A (M (A ratR.one ratR.one) (M c Ea)) eps) (N (M (A ratR.one ratR.one) (M c Em)))) := by
  have k1 : A (A (M (A ratR.one ratR.one) (M c Ea)) eps) (N (M (A ratR.one ratR.one) (M c Em)))
      = A (A (M (M (A ratR.one ratR.one) c) (A (M halfQ (A Ea Eb)) (N Em))) (A (A (M c Ea) eps) (N (M c Eb))))
        (M (M c (A Ea Eb)) (A ratR.one (N (M (A ratR.one ratR.one) halfQ)))) := by lib_ring
  rw [e] at k1
  have k2 : A (A (M (M (A ratR.one ratR.one) c) (A (M halfQ (A Ea Eb)) (N Em))) (A (A (M c Ea) eps) (N (M c Eb))))
        (M (M c (A Ea Eb)) (A ratR.one (N ratR.one)))
      = A (M (M (A ratR.one ratR.one) c) (A (M halfQ (A Ea Eb)) (N Em))) (A (A (M c Ea) eps) (N (M c Eb))) := by
    lib_ring
  exact PpLip.nn_eq (k1.trans k2) (ratPos.nn_add _ _
    (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (ratPos.nn_add _ _ E0Bound.nn_one E0Bound.nn_one) hc) mc) s3)

/-- **The gap: a good midpoint below c' nu^2 has 2 h nu E(m) <= 2 h nu E(a) + eps.** -/
theorem mid_gap (c' : Q) (hs : EnstStep3.StretchHalf c') (R : Nat) (ν h eps : Q) (hν0 : 0 < ν.num)
    (hν : ratPos.nn ν) (hh : ratPos.nn h) (a b : K3 → V) (gm : GoodState R (mid a b))
    (hE : leQ (enstrophy R (mid a b)) (mulQ c' (mulQ ν ν)))
    (hr : ratPos.nn (A eps (N (lsumK (fun k => vnorm2 (cnRes R ν h a b k)) (box R))))) :
    ratPos.nn (A (A (M (A ratR.one ratR.one) (M (M h ν) (lsumK (fun k => M (k2 k) (vnorm2 (a k))) (box R)))) eps)
      (N (M (A ratR.one ratR.one) (M (M h ν) (lsumK (fun k => M (k2 k) (vnorm2 (mid a b k))) (box R)))))) := by
  have s3 := EnstStep3.step3 R ν h eps hν hh a b (hs R ν (mid a b) hν0 gm hE) hr
  have mc := MidConv.mid_enst a b (box R)
  have e : M (A ratR.one ratR.one) halfQ = ratR.one := CNZero.two_half
  exact gap_alg (M h ν) _ _ _ eps e (ratPos.nn_mul _ _ hh hν) s3 mc

end MidGap

#print axioms MidGap.gap_alg
#print axioms MidGap.mid_gap
