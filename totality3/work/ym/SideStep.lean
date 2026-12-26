/-
  ym/SideStep — T45, CL1-b3, step 4b, route 3: doubling a side that lies in the plane of the first twist.
  With that side as the time direction the two partition functions are traces of powers of two different kernels V and W on the same slices
  (the flux of W lies inside the slice), and the ratio is r(t) = tr W^t / tr V^t.
    tr_cube    (tr W^t)³ ≤ (tr W^(t/2))² tr W^(2t)
    side_dbl   **r(2t) ≥ u(t) r(t)²** with u(t) = tr W^t / (tr W^(t/2))², written without division
    loss_mono  **u(2t) ≥ u(t)**: the loss does not grow under doubling
    side_loss  if (tr W^(t/2))² ≤ C tr W^t then r(t)² ≤ C r(2t)
    SideCell   the open statement: one C for all boxes of sides L, L, L and time L, L = 4(r+1), at a fixed coupling
  Lean 4 core only, no axioms.
-/
import ym.BoxIter

namespace SideStep

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI SliceKer SliceDbl BoxIter BoxKer LatKer

/-- the index of 2t from the index of t -/
def d2 (a : Nat) : Nat := a + a + 1

section
variable (S : Nat) (V W : MP) (hV : Sy S V) (hW : Sy S W)

include hW in
theorem tr_cube (gW : G1 S W) (r : Nat) :
    ratO.le (ratR.mul (tr S (kp S W (d2 (d2 r)))) (ratR.mul (tr S (kp S W (d2 (d2 r)))) (tr S (kp S W (d2 (d2 r))))))
      (ratR.mul (ratR.mul (tr S (kp S W (d2 r))) (tr S (kp S W (d2 r)))) (tr S (kp S W (d2 (d2 (d2 r)))))) := by
  have a := log_conv S W hW r (r + r + r + 2)
  have b := log_conv S W hW (r + r + 1) (r + r + 1 + (r + r + 1) + 1)
  rw [show r + (r + r + r + 2) + 1 = r + r + 1 + (r + r + 1) + 1 by lib_nat] at a
  rw [show r + r + 1 + (r + r + 1 + (r + r + 1) + 1) + 1 = r + r + r + 2 + (r + r + r + 2) + 1 by lib_nat] at b
  have p : ∀ n, YMChain.Pos ratR ratO (tr S (kp S W n)) := fun n => by
    have q := tr_ge S _ (kp_ge S W gW n)
    exact ⟨ratO.le_trans _ _ _ one_nn q, fun e => by
      rw [e] at q
      exact HaarGenS.one_ne (ratO.le_antisymm _ _ q one_nn)⟩
  exact DblStep.cube _ _ _ _ (p _).1 (p _) (p (r + r + r + 2 + (r + r + r + 2) + 1)).1 a b

theorem mul_le (a b c : Q) (hc : ratO.le ratR.zero c) (h : ratO.le a b) : ratO.le (ratR.mul c a) (ratR.mul c b) := by
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (ratO.mul_nonneg _ _ hc (UVRec.to_sub ratR ratO _ _ h)) (R2aAbs.leq ratR ratO _ _ ?_)
  lib_ring

theorem tr_nn (A : MP) (hA : G1 S A) : ratO.le ratR.zero (tr S A) := ratO.le_trans _ _ _ one_nn (tr_ge S A hA)

include hV hW in
/-- **the ratio at twice the side** -/
theorem side_dbl (gV : G1 S V) (gW : G1 S W) (r : Nat) :
    ratO.le (ratR.mul (ratR.mul (tr S (kp S W (d2 (d2 r)))) (ratR.mul (tr S (kp S W (d2 (d2 r)))) (tr S (kp S W (d2 (d2 r)))))) (tr S (kp S V (d2 (d2 (d2 r))))))
      (ratR.mul (ratR.mul (ratR.mul (tr S (kp S W (d2 r))) (tr S (kp S W (d2 r)))) (tr S (kp S W (d2 (d2 (d2 r))))))
        (ratR.mul (tr S (kp S V (d2 (d2 r)))) (tr S (kp S V (d2 (d2 r)))))) := by
  have a := tr_cube S W hW gW r
  have b := tr_dbl S V hV (d2 r)
  have p := tr_nn S _ (kp_ge S V gV (d2 (d2 (d2 r))))
  have h0 := tr_nn S _ (kp_ge S W gW (d2 r))
  have D0 := tr_nn S _ (kp_ge S W gW (d2 (d2 (d2 r))))
  have x := mul_le _ _ _ p a
  have y := mul_le _ _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ h0 h0) D0) b
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (ratR.mul_comm _ _)) (ratO.le_trans _ _ _ x (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (ratR.mul_comm _ _)) y))

include hW in
/-- **the loss does not grow** -/
theorem loss_mono (gW : G1 S W) (C : Q) (r : Nat) (h : ratO.le (ratR.mul (tr S (kp S W (d2 r))) (tr S (kp S W (d2 r)))) (ratR.mul C (tr S (kp S W (d2 (d2 r)))))) :
    ratO.le (ratR.mul (tr S (kp S W (d2 (d2 r)))) (tr S (kp S W (d2 (d2 r))))) (ratR.mul C (tr S (kp S W (d2 (d2 (d2 r)))))) := by
  have a := tr_cube S W hW gW r
  have D0 := tr_nn S _ (kp_ge S W gW (d2 (d2 (d2 r))))
  have q := tr_ge S _ (kp_ge S W gW (d2 (d2 r)))
  have T0 : YMChain.Pos ratR ratO (tr S (kp S W (d2 (d2 r)))) := ⟨ratO.le_trans _ _ _ one_nn q, fun e => by
    rw [e] at q
    exact HaarGenS.one_ne (ratO.le_antisymm _ _ q one_nn)⟩
  have a1 := UVRec.to_sub ratR ratO _ _ a
  have a2 := ratO.mul_nonneg _ _ D0 (UVRec.to_sub ratR ratO _ _ h)
  refine DblStep.of_id _ _ _ _ T0 ?_ (DblStep.nn_add _ _ a1 a2)
  lib_ring

include hV hW in
theorem side_loss (gV : G1 S V) (gW : G1 S W) (C : Q) (r : Nat) (h : ratO.le (ratR.mul (tr S (kp S W (d2 r))) (tr S (kp S W (d2 r)))) (ratR.mul C (tr S (kp S W (d2 (d2 r)))))) :
    ratO.le (ratR.mul (ratR.mul (tr S (kp S W (d2 (d2 r)))) (tr S (kp S W (d2 (d2 r))))) (tr S (kp S V (d2 (d2 (d2 r))))))
      (ratR.mul (ratR.mul C (tr S (kp S W (d2 (d2 (d2 r)))))) (ratR.mul (tr S (kp S V (d2 (d2 r)))) (tr S (kp S V (d2 (d2 r)))))) := by
  have a := loss_mono S W hW gW C r h
  have b := tr_dbl S V hV (d2 r)
  have p := tr_nn S _ (kp_ge S V gV (d2 (d2 (d2 r))))
  have T0 := tr_nn S _ (kp_ge S W gW (d2 (d2 r)))
  have x := mul_le _ _ _ p a
  have c0 : ratO.le ratR.zero (ratR.mul C (tr S (kp S W (d2 (d2 (d2 r)))))) := ratO.le_trans _ _ _ (ratO.mul_nonneg _ _ T0 T0) a
  have y := mul_le _ _ _ c0 b
  exact ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (ratR.mul_comm _ _)) (ratO.le_trans _ _ _ x (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (ratR.mul_comm _ _)) y))

end

/-- the slice kernel of the box of side 4(r+1) with the signs σ -/
def Wr (σ : Nat → Tr → Nat × Nat → Q) (g : Q) (m r : Nat) : MP := Vb (cu (4 * (r + 1))) m g (σ r)

/-- **the open statement**: at the coupling g = β/2 one C bounds the loss for every side L = 4(r+1) at the time L, at all large orders -/
def SideCell (σ : Nat → Tr → Nat × Nat → Q) (g C : Q) : Prop := ∀ r, ∃ m0, ∀ m, m0 ≤ m →
  ratO.le (ratR.mul (tr (Sl (cu (4 * (r + 1)))) (kp (Sl (cu (4 * (r + 1)))) (Wr σ g m r) (d2 r))) (tr (Sl (cu (4 * (r + 1)))) (kp (Sl (cu (4 * (r + 1)))) (Wr σ g m r) (d2 r))))
    (ratR.mul C (tr (Sl (cu (4 * (r + 1)))) (kp (Sl (cu (4 * (r + 1)))) (Wr σ g m r) (d2 (d2 r)))))

/-- what the cell gives: r(L)² ≤ C r(2L) for the box L × L × L × t, t = L, 2L, against the box without signs in the slice -/
theorem cell_use (σ τ : Nat → Tr → Nat × Nat → Q) (g C : Q) (h : SideCell σ g C) (r : Nat) : ∃ m0, ∀ m, m0 ≤ m →
    ratO.le (ratR.mul (ratR.mul (tr (Sl (cu (4 * (r + 1)))) (kp (Sl (cu (4 * (r + 1)))) (Wr σ g m r) (d2 (d2 r)))) (tr (Sl (cu (4 * (r + 1)))) (kp (Sl (cu (4 * (r + 1)))) (Wr σ g m r) (d2 (d2 r)))))
        (tr (Sl (cu (4 * (r + 1)))) (kp (Sl (cu (4 * (r + 1)))) (Wr τ g m r) (d2 (d2 (d2 r))))))
      (ratR.mul (ratR.mul C (tr (Sl (cu (4 * (r + 1)))) (kp (Sl (cu (4 * (r + 1)))) (Wr σ g m r) (d2 (d2 (d2 r))))))
        (ratR.mul (tr (Sl (cu (4 * (r + 1)))) (kp (Sl (cu (4 * (r + 1)))) (Wr τ g m r) (d2 (d2 r)))) (tr (Sl (cu (4 * (r + 1)))) (kp (Sl (cu (4 * (r + 1)))) (Wr τ g m r) (d2 (d2 r)))))) := by
  obtain ⟨m0, hm⟩ := h r
  exact ⟨m0, fun m h0 => side_loss (Sl (cu (4 * (r + 1)))) (Wr τ g m r) (Wr σ g m r) (ker_sy _ _ _ g _ _ (ps_lt _ _) (ts_lt _)) (ker_sy _ _ _ g _ _ (ps_lt _ _) (ts_lt _))
    (ker_ge _ _ m g _ _) (ker_ge _ _ m g _ _) C r (hm m h0)⟩

end SideStep

#print axioms SideStep.tr_cube
#print axioms SideStep.side_dbl
#print axioms SideStep.loss_mono
#print axioms SideStep.side_loss
#print axioms SideStep.cell_use
