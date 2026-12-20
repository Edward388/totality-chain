/-
  ns/MidContr.lean — T37 goal G795cnB-S6e2b (the midpoint Picard map contracts): for fields a, b0, b1 supported in the
  box, the difference e = midNext a b1 - midNext a b0 of two midpoint Picard steps (ns/MidNext) satisfies, with
  nu' = nu/2, d = (b1 - b0)/2 (ns/MidDiff.hd) and the midpoints m0 = (a + b0)/2, m1 = (a + b1)/2,
      2 nu' (X_e + h nu' D_e) <= nu' (X_d + h nu' D_d)
  as soon as 192 X <= nu', X_m0 <= 2 X and h nu' D_m1 <= 2 X (ns/PicardContr.pc_contr with viscosity nu/2).
    hd_supp     d vanishes off the box
    mid_supp0   the midpoint vanishes off the box
    mid_contr   the contraction
  Lean 4 core plus ns/MidDiff, ns/PicardContr. Proofs by hand.
-/
import ns.MidDiff
import ns.PicardContr

namespace MidContr
open LibRat LibRing NSChain RatModel GalerkinQ FlatV BdLip CxBd ShiftSum VAbs WienerImp PicardBall PicardNext MidNext

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **The half difference vanishes off the box.** -/
theorem hd_supp (R : Nat) (b0 b1 : K3 → V)
    (hb0 : ∀ q, inBox R q = false → b0 q = vz) (hb1 : ∀ q, inBox R q = false → b1 q = vz) :
    ∀ q, inBox R q = false → vabs (MidDiff.hd b0 b1 q) = ratR.zero := fun q hq => by
  show vabs (vsc GalerkinCN.halfQ (vadd (b1 q) (vneg (b0 q)))) = ratR.zero
  rw [hb0 q hq, hb1 q hq]
  all_goals rfl

/-- **The midpoint vanishes off the box.** -/
theorem mid_supp0 (R : Nat) (a b : K3 → V)
    (ha : ∀ q, inBox R q = false → a q = vz) (hb : ∀ q, inBox R q = false → b q = vz) :
    ∀ q, inBox R q = false → vabs (GalerkinCN.mid a b q) = ratR.zero := fun q hq => by
  show vabs (vsc GalerkinCN.halfQ (vadd (a q) (b q))) = ratR.zero
  rw [ha q hq, hb q hq]
  all_goals rfl

/-- **The midpoint Picard map contracts.** -/
theorem mid_contr (R : Nat) (h nu X : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (a b0 b1 : K3 → V)
    (ha : ∀ q, inBox R q = false → a q = vz)
    (hb0 : ∀ q, inBox R q = false → b0 q = vz) (hb1 : ∀ q, inBox R q = false → b1 q = vz)
    (hX : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M c48 (A (A X X) (A X X))))))
    (hm0 : ratPos.nn (A (A X X) (N (wX R (GalerkinCN.mid a b0)))))
    (hm1 : ratPos.nn (A (A X X) (N (M (M h (M nu GalerkinCN.halfQ)) (wD R (GalerkinCN.mid a b1)))))) :
    ratPos.nn (A (M (M nu GalerkinCN.halfQ) (A (wX R (MidDiff.hd b0 b1))
        (M (M h (M nu GalerkinCN.halfQ)) (wD R (MidDiff.hd b0 b1)))))
      (N (M (A (M nu GalerkinCN.halfQ) (M nu GalerkinCN.halfQ))
        (A (wX R (fun k => vadd (midNext R h nu a b1 k) (vneg (midNext R h nu a b0 k))))
          (M (M h (M nu GalerkinCN.halfQ))
            (wD R (fun k => vadd (midNext R h nu a b1 k) (vneg (midNext R h nu a b0 k))))))))) :=
  PicardContr.pc_contr R h (M nu GalerkinCN.halfQ) X hh (ratPos.nn_mul _ _ hnu hf_nn)
    (fun k => vadd (midNext R h nu a b1 k) (vneg (midNext R h nu a b0 k))) (MidDiff.hd b0 b1)
    (GalerkinCN.mid a b0) (GalerkinCN.mid a b1)
    (hd_supp R b0 b1 hb0 hb1) (mid_supp0 R a b1 ha hb1)
    (fun k hk => MidDiff.mid_diff R h nu hh hnu a b0 b1 k hk) hX hm0 hm1

end MidContr

#print axioms MidContr.hd_supp
#print axioms MidContr.mid_supp0
#print axioms MidContr.mid_contr
