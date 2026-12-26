/-
  ym/TwGap — T45, CL1-b3, step 2: the covariant difference around the background V of the singly twisted box has a gap.
    ad1, ad2    conjugation by V_1 and V_2 acts on the three colour components by signs
    gap         **4 Σ_z |A(z)|² ≤ 4^k Σ_z (|D_1 A(z)|² + |D_2 A(z)|²)** for every field A of colour vectors on the box of side 2^k,
                D_μ A(z) = V(z,μ) A(z+μ) V(z,μ)* − A(z)
  So V has no zero modes and no soft modes below 4/4^k, and the quadratic form around it is a direct sum of free lattice
  Laplacians with sign changes at the boundary, one for each colour component.  Lean 4 core only, no axioms.
-/
import ym.TwPoin

namespace TwGap

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing SphPos
open TwistGap SheetSum TwistBox RpPlaq BoxFlux BgPlaq TwPoin
open SU2Char (cN)

/-- conjugation of the colour vector (x, y, z) by g -/
def Ad (g : H4 Q) (x y z : Q) : H4 Q := qm ratR (qm ratR g ⟨ratR.zero, ⟨x, y, z⟩⟩) (qc ratR g)

theorem ad1 (w : St) (x y z : Q) : (Ad (bg w 1) x y z).v.x = x ∧ (Ad (bg w 1) x y z).v.y = ratR.mul (sx w.2.1) y ∧ (Ad (bg w 1) x y z).v.z = ratR.mul (sx w.2.1) z := by
  unfold Ad sx
  show (qm ratR (qm ratR (cond (Nat.beq w.2.1 0) I4 (qo ratR)) _) (qc ratR (cond (Nat.beq w.2.1 0) I4 (qo ratR)))).v.x = _ ∧
    (qm ratR (qm ratR (cond (Nat.beq w.2.1 0) I4 (qo ratR)) _) (qc ratR (cond (Nat.beq w.2.1 0) I4 (qo ratR)))).v.y = _ ∧
    (qm ratR (qm ratR (cond (Nat.beq w.2.1 0) I4 (qo ratR)) _) (qc ratR (cond (Nat.beq w.2.1 0) I4 (qo ratR)))).v.z = _
  cases Nat.beq w.2.1 0 <;> refine ⟨?_, ?_, ?_⟩ <;>
  · dsimp only [cond, I4, qo, qm, qc, dot, cr, ad, ng, sc]
    lib_ring

theorem ad2 (w : St) (x y z : Q) : (Ad (bg w 2) x y z).v.x = ratR.mul (sx w.2.2.1) x ∧ (Ad (bg w 2) x y z).v.y = y ∧ (Ad (bg w 2) x y z).v.z = ratR.mul (sx w.2.2.1) z := by
  unfold Ad sx
  show (qm ratR (qm ratR (cond (Nat.beq w.2.2.1 0) J4 (qo ratR)) _) (qc ratR (cond (Nat.beq w.2.2.1 0) J4 (qo ratR)))).v.x = _ ∧
    (qm ratR (qm ratR (cond (Nat.beq w.2.2.1 0) J4 (qo ratR)) _) (qc ratR (cond (Nat.beq w.2.2.1 0) J4 (qo ratR)))).v.y = _ ∧
    (qm ratR (qm ratR (cond (Nat.beq w.2.2.1 0) J4 (qo ratR)) _) (qc ratR (cond (Nat.beq w.2.2.1 0) J4 (qo ratR)))).v.z = _
  cases Nat.beq w.2.2.1 0 <;> refine ⟨?_, ?_, ?_⟩ <;>
  · dsimp only [cond, J4, qo, qm, qc, dot, cr, ad, ng, sc]
    lib_ring

/-- |V(z,μ) A(z+μ) V(z,μ)* − A(z)|² -/
def D2 (k μ : Nat) (X Y Z : St → Q) (w : St) : Q :=
  ratR.add (ratR.add (sq (ratR.add (Ad (bg w μ) (X (up k w μ)) (Y (up k w μ)) (Z (up k w μ))).v.x (ratR.neg (X w))))
    (sq (ratR.add (Ad (bg w μ) (X (up k w μ)) (Y (up k w μ)) (Z (up k w μ))).v.y (ratR.neg (Y w)))))
    (sq (ratR.add (Ad (bg w μ) (X (up k w μ)) (Y (up k w μ)) (Z (up k w μ))).v.z (ratR.neg (Z w))))

/-- **the gap around the background of the singly twisted box** -/
theorem gap (k : Nat) (X Y Z : St → Q) :
    ratO.le (ratR.mul (cN ratR 4) (sl (fun w => ratR.add (ratR.add (sq (X w)) (sq (Y w))) (sq (Z w))) (sts k)))
      (ratR.mul (ratR.mul (cN ratR (2 ^ k)) (cN ratR (2 ^ k))) (sl (fun w => ratR.add (D2 k 1 X Y Z w) (D2 k 2 X Y Z w)) (sts k))) := by
  have bx := box2 k X
  have byy := box1 k Y
  have bz := box1 k Z
  have n0 := ratO.mul_nonneg _ _ (B2Box.cN_nn ratR ratO one_nn (2 ^ k)) (B2Box.cN_nn ratR ratO one_nn (2 ^ k))
  have m : ratO.le (sl (fun w => ratR.add (ratR.add (sq (ratR.add (ratR.mul (sx w.2.2.1) (X (up k w 2))) (ratR.neg (X w)))) (sq (ratR.add (ratR.mul (sx w.2.1) (Y (up k w 1))) (ratR.neg (Y w)))))
      (sq (ratR.add (ratR.mul (sx w.2.1) (Z (up k w 1))) (ratR.neg (Z w))))) (sts k)) (sl (fun w => ratR.add (D2 k 1 X Y Z w) (D2 k 2 X Y Z w)) (sts k)) := by
    refine sl_le _ _ _ (fun w _ => ?_)
    show ratO.le _ (ratR.add (D2 k 1 X Y Z w) (D2 k 2 X Y Z w))
    unfold D2
    obtain ⟨a1, a2, a3⟩ := ad1 w (X (up k w 1)) (Y (up k w 1)) (Z (up k w 1))
    obtain ⟨b1, b2, b3⟩ := ad2 w (X (up k w 2)) (Y (up k w 2)) (Z (up k w 2))
    rw [a1, a2, a3, b1, b2, b3]
    refine UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ (sq0 (ratR.add (X (up k w 1)) (ratR.neg (X w)))) (sq0 (ratR.add (Y (up k w 2)) (ratR.neg (Y w)))))
      (sq0 (ratR.add (ratR.mul (sx w.2.2.1) (Z (up k w 2))) (ratR.neg (Z w))))) ?_
    unfold sq
    lib_ring
  generalize sl (fun w => ratR.add (D2 k 1 X Y Z w) (D2 k 2 X Y Z w)) (sts k) = R at m ⊢
  rw [sl_add, sl_add] at m ⊢
  have m' := ratO.mul_nonneg _ _ n0 (UVRec.to_sub ratR ratO _ _ m)
  exact UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ (UVRec.to_sub ratR ratO _ _ bx) (UVRec.to_sub ratR ratO _ _ byy))
    (UVRec.to_sub ratR ratO _ _ bz)) m') (by lib_ring)

end TwGap

#print axioms TwGap.ad1
#print axioms TwGap.ad2
#print axioms TwGap.gap
