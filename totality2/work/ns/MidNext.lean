/-
  ns/MidNext.lean — T37 goal G795cnB-S6e1 (the Picard map of the Crank-Nicolson midpoint step): with
      c_k = 1 + h nu |k|^2 / 2,   d_k = 1 - h nu |k|^2 / 2
  the map
      midNext a b k = c_k^(-1) (d_k a_k + h N((a + b)/2)_k)   on the box,   0 off the box
  satisfies c_k midNext_k = d_k a_k + h N(mid a b)_k, and its Crank-Nicolson residual (stmt/NSCNR.cnRes) is
      cnRes a (midNext a b) k = h (N(mid a b)_k - N(mid a (midNext a b))_k)    on the box,
  so a fixed point up to a small difference of the nonlinear terms is an approximate Crank-Nicolson step.
    hf_nn          1/2 >= 0
    cM, dM, cM_inv the coefficients and c_k c_k^(-1) = 1
    midNext, mid_rel, mid_supp
    res_comp       the scalar identity behind the residual
    mid_res        the residual formula
  Lean 4 core plus ns/PicardNext, ns/CNZero, stmt/NSCNR. Proofs by hand.
-/
import ns.PicardNext
import ns.CNZero
import stmt.NSCNR

namespace MidNext
open LibRat LibRing NSChain RatModel GalerkinQ FlatV BdLip CxBd ShiftSum VAbs WienerImp PicardBall PicardNext

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **1/2 >= 0.** -/
theorem hf_nn : ratPos.nn GalerkinCN.halfQ := ScaleBack.nn_inv' (qI 2) ⟨2, rfl⟩

/-- c_k = 1 + h nu |k|^2 / 2. -/
def cM (h nu : Q) (k : K3) : Q := A ratR.one (M (M h nu) (M GalerkinCN.halfQ (k2 k)))

/-- d_k = 1 - h nu |k|^2 / 2. -/
def dM (h nu : Q) (k : K3) : Q := A ratR.one (N (M (M h nu) (M GalerkinCN.halfQ (k2 k))))

theorem cM_inv (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (k : K3) :
    M (cM h nu k) (invQ (cM h nu k)) = ratR.one :=
  mul_invQ _ (one_add_ne _ (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hh hnu)
    (ratPos.nn_mul _ _ hf_nn (GridCoer.k2_nn k))))

/-- The Picard map of the midpoint step. -/
def midNext (R : Nat) (h nu : Q) (a b : K3 → V) (k : K3) : V :=
  if inBox R k then vsc (invQ (cM h nu k)) (vadd (vsc (dM h nu k) (a k)) (vsc h (nonlin R (GalerkinCN.mid a b) k)))
  else vz

/-- **c_k midNext_k = d_k a_k + h N(mid a b)_k on the box.** -/
theorem mid_rel (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (a b : K3 → V) :
    ∀ k, k ∈ box R → vsc (cM h nu k) (midNext R h nu a b k)
      = vadd (vsc (dM h nu k) (a k)) (vsc h (nonlin R (GalerkinCN.mid a b) k)) := by
  intro k hk
  have hb := box_in R k hk
  show vsc (cM h nu k) (if inBox R k then vsc (invQ (cM h nu k))
      (vadd (vsc (dM h nu k) (a k)) (vsc h (nonlin R (GalerkinCN.mid a b) k))) else vz) = _
  rw [hb]
  exact vsc_inv _ _ _ (cM_inv h nu hh hnu k)

/-- **midNext vanishes off the box.** -/
theorem mid_supp (R : Nat) (h nu : Q) (a b : K3 → V) :
    ∀ q, inBox R q = false → midNext R h nu a b q = vz := by
  intro q hq
  show (if inBox R q then vsc (invQ (cM h nu q))
      (vadd (vsc (dM h nu q) (a q)) (vsc h (nonlin R (GalerkinCN.mid a b) q))) else vz) = vz
  rw [hq]
  all_goals rfl

/-- **The scalar identity: b - a - h (m - nu q (a + b)/2) = h (n - m) when c b = d a + h n.** -/
theorem res_comp (h nu q hf a b n m : Q)
    (rel : M (A ratR.one (M (M h nu) (M hf q))) b = A (M (A ratR.one (N (M (M h nu) (M hf q)))) a) (M h n)) :
    A b (M (N ratR.one) (A a (M h (A m (M (N ratR.one) (M (M nu q) (M hf (A a b))))))))
      = M h (A n (M (N ratR.one) m)) := by
  calc A b (M (N ratR.one) (A a (M h (A m (M (N ratR.one) (M (M nu q) (M hf (A a b))))))))
        = A (M h (A n (M (N ratR.one) m)))
            (A (M (A ratR.one (M (M h nu) (M hf q))) b) (N (A (M (A ratR.one (N (M (M h nu) (M hf q)))) a) (M h n)))) := by
          lib_ring
    _ = A (M h (A n (M (N ratR.one) m)))
          (A (A (M (A ratR.one (N (M (M h nu) (M hf q)))) a) (M h n))
            (N (A (M (A ratR.one (N (M (M h nu) (M hf q)))) a) (M h n)))) := by rw [rel]
    _ = M h (A n (M (N ratR.one) m)) := by
          generalize A (M (A ratR.one (N (M (M h nu) (M hf q)))) a) (M h n) = X
          lib_ring

/-- **The Crank-Nicolson residual of midNext.** -/
theorem mid_res (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (a b : K3 → V) :
    ∀ k, k ∈ box R → Open.NS.cnRes R nu h a (midNext R h nu a b) k
      = vsc h (vadd (nonlin R (GalerkinCN.mid a b) k) (vneg (nonlin R (GalerkinCN.mid a (midNext R h nu a b)) k))) := by
  intro k hk
  have rel := mid_rel R h nu hh hnu a b k hk
  apply CNZero.v_ext
  · exact res_comp h nu (k2 k) GalerkinCN.halfQ _ _ _ _ (congrArg (fun v => v.x.re) rel)
  · exact res_comp h nu (k2 k) GalerkinCN.halfQ _ _ _ _ (congrArg (fun v => v.x.im) rel)
  · exact res_comp h nu (k2 k) GalerkinCN.halfQ _ _ _ _ (congrArg (fun v => v.y.re) rel)
  · exact res_comp h nu (k2 k) GalerkinCN.halfQ _ _ _ _ (congrArg (fun v => v.y.im) rel)
  · exact res_comp h nu (k2 k) GalerkinCN.halfQ _ _ _ _ (congrArg (fun v => v.z.re) rel)
  · exact res_comp h nu (k2 k) GalerkinCN.halfQ _ _ _ _ (congrArg (fun v => v.z.im) rel)

end MidNext

#print axioms MidNext.hf_nn
#print axioms MidNext.cM
#print axioms MidNext.dM
#print axioms MidNext.cM_inv
#print axioms MidNext.midNext
#print axioms MidNext.mid_rel
#print axioms MidNext.mid_supp
#print axioms MidNext.res_comp
#print axioms MidNext.mid_res
