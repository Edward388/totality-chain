/-
  lib/WeierComm.lean — T46 shared library, cycle 787 (G721): commutativity of chord addition and involutivity of negation (general Weierstrass form).

    third_x_comm   x' = l² + a₁l − a₂ − x₀ − x₁ is symmetric in x₀, x₁
    line_comm      y₁ = y₀ + l(x₁ − x₀) ⇒ line value y₀ + l(X − x₀) = y₁ + l(X − x₁)  (all X)
    add_comm_pt    both coordinates of P₀ + Q = both coordinates of Q + P₀
    ny_ny          −(−P) = P
  Lean 4 core only, no axioms.
-/
import lib.WeierDom

namespace LibWeierComm
open DetChain LibRing LibWeierChord LibWeierDom

variable {R : Type} (K : CRing R) (a1 a2 a3 : R)

def thx (l x0 x1 : R) : R := K.add (K.add (K.add (K.add (K.mul l l) (K.mul a1 l)) (K.neg a2)) (K.neg x0)) (K.neg x1)

theorem third_x_comm (l x0 x1 : R) : thx K a1 a2 l x0 x1 = thx K a1 a2 l x1 x0 := by unfold thx; lib_ring

theorem line_comm (l x0 y0 x1 y1 X : R) (h : y1 = K.add y0 (K.mul l (K.add x1 (K.neg x0)))) :
    K.add y0 (K.mul l (K.add X (K.neg x0))) = K.add y1 (K.mul l (K.add X (K.neg x1))) := by
  rw [h]; lib_ring

/-- **P₀ + Q = Q + P₀ (coordinates).** -/
theorem add_comm_pt (l x0 y0 x1 y1 : R) (h : y1 = K.add y0 (K.mul l (K.add x1 (K.neg x0)))) :
    thx K a1 a2 l x0 x1 = thx K a1 a2 l x1 x0 ∧
    ny K a1 a3 (thx K a1 a2 l x0 x1) (K.add y0 (K.mul l (K.add (thx K a1 a2 l x0 x1) (K.neg x0))))
      = ny K a1 a3 (thx K a1 a2 l x1 x0) (K.add y1 (K.mul l (K.add (thx K a1 a2 l x1 x0) (K.neg x1)))) := by
  refine ⟨third_x_comm K a1 a2 l x0 x1, ?_⟩
  rw [← third_x_comm K a1 a2 l x0 x1, ← line_comm K l x0 y0 x1 y1 _ h]

theorem ny_ny (x y : R) : ny K a1 a3 x (ny K a1 a3 x y) = y := by unfold ny; lib_ring

end LibWeierComm

#print axioms LibWeierComm.add_comm_pt
#print axioms LibWeierComm.ny_ny

#print axioms LibWeierComm.third_x_comm
#print axioms LibWeierComm.line_comm
