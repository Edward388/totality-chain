/-
  ym/SU2Cone — T45C-CL1-G-b step 4c: the normalised SU(2) product coefficient is back in a cone of the same
  shape.  If c_k ≤ A A' y^{2k} (k + 1)² (k + 2) (ym/SU2Norm.norm_le with ym/SU2Step.step_su2) then
      c_k ≤ (2 A A') (8 y²)^k,
  using (k + 2) ≤ 2 (k + 1) and the polynomial absorption (k + 1)³ z^k ≤ (8 z)^k of ym/PolyAbs at z = y².
    pw_sq       y^{k+k} = (y²)^k
    q_le        (k + 1)² (k + 2) ≤ 2 (k + 1)³
    cone_back   the statement above
  Lean 4 core only, no axioms.
-/
import ym.SU2Norm
import ym.PolyAbs

namespace SU2Cone

open YMChain LinkIntegral SU2Char PolyAbs

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem pw_sq (y : R) (k : Nat) : pwR K y (k + k) = pwR K (K.mul y y) k := by
  rw [GKS.pwR_add, GKS2.pwR_mul K]

theorem q_le (h1 : O.le K.zero K.one) (k : Nat) :
    O.le (K.mul (K.mul (cN K (k + 1)) (cN K (k + 1))) (K.add (cN K (k + 1)) K.one))
      (K.mul (SU2Strong4D.two K) (cube K (cN K (k + 1)))) := by
  have hn : O.le (K.add (cN K (k + 1)) K.one) (K.mul (SU2Strong4D.two K) (cN K (k + 1))) := by
    have m := GaussMom.cN_mono K O h1 (k + 1 + 1) ((k + 1) + (k + 1)) (by lib_nat_le)
    rw [cN_add K (k + 1) 1, SU2CharExp.cN_one, cN_add K (k + 1) (k + 1)] at m
    have e : K.add (cN K (k + 1)) (cN K (k + 1)) = K.mul (SU2Strong4D.two K) (cN K (k + 1)) := by
      show _ = K.mul (K.add K.one K.one) _; lib_ring
    rw [e] at m; exact m
  have kk : O.le K.zero (K.mul (cN K (k + 1)) (cN K (k + 1))) :=
    O.mul_nonneg _ _ (B2Box.cN_nn K O h1 _) (B2Box.cN_nn K O h1 _)
  have s := ExpProdTail.mul_le_l K O _ kk hn
  have e : K.mul (K.mul (cN K (k + 1)) (cN K (k + 1))) (K.mul (SU2Strong4D.two K) (cN K (k + 1))) =
      K.mul (SU2Strong4D.two K) (cube K (cN K (k + 1))) := by unfold cube; lib_ring
  rw [e] at s; exact s

/-- **back in the cone** -/
theorem cone_back (h1 : O.le K.zero K.one) (y A A' c : R) (hy0 : O.le K.zero y) (hA : O.le K.zero A)
    (hA' : O.le K.zero A') (k : Nat)
    (hc : O.le c (K.mul (K.mul A A') (K.mul (pwR K y (k + k))
      (K.mul (K.mul (cN K (k + 1)) (cN K (k + 1))) (K.add (cN K (k + 1)) K.one))))) :
    O.le c (K.mul (K.mul (SU2Strong4D.two K) (K.mul A A'))
      (pwR K (K.mul (cube K (SU2Strong4D.two K)) (K.mul y y)) k)) := by
  refine O.le_trans _ _ _ hc ?_
  have AA := O.mul_nonneg _ _ hA hA'
  have yy : O.le K.zero (K.mul y y) := O.mul_nonneg _ _ hy0 hy0
  have pz := AreaLower.pw_nn K O (K.mul y y) yy h1 k
  rw [pw_sq K y k]
  have s1 := ExpProdTail.mul_le_l K O _ pz (q_le K O h1 k)
  have pa := poly_abs K O h1 (K.mul y y) yy k
  have t0 : O.le K.zero (SU2Strong4D.two K) := by
    have := O.add_le_add _ _ _ _ h1 h1; rw [K.zero_add] at this; exact this
  have s2 := ExpProdTail.mul_le_l K O _ t0 pa
  have e : K.mul (pwR K (K.mul y y) k) (K.mul (SU2Strong4D.two K) (cube K (cN K (k + 1)))) =
      K.mul (SU2Strong4D.two K) (K.mul (cube K (cN K (k + 1))) (pwR K (K.mul y y) k)) := by lib_ring
  rw [e] at s1
  have s := O.le_trans _ _ _ s1 s2
  have f := ExpProdTail.mul_le_l K O _ AA s
  have e2 : K.mul (K.mul A A') (K.mul (SU2Strong4D.two K) (pwR K (K.mul (cube K (SU2Strong4D.two K)) (K.mul y y)) k)) =
      K.mul (K.mul (SU2Strong4D.two K) (K.mul A A')) (pwR K (K.mul (cube K (SU2Strong4D.two K)) (K.mul y y)) k) := by
    lib_ring
  rw [e2] at f; exact f

end SU2Cone

#print axioms SU2Cone.pw_sq
#print axioms SU2Cone.q_le
#print axioms SU2Cone.cone_back
