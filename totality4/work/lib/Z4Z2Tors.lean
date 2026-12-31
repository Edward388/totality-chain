/-
  lib/Z4Z2Tors.lean — T46 shared library, cycle 691 (G541–G545): Z/4 × Z/2 torsion of y² = x(x + a²)(x + b²) (closed form).

  E = LibChordA.onE K (a² + b²) (a²b²) 0. Seven affine torsion points:
    T₀ = (0,0), T_a = (−a², 0), T_b = (−b², 0), P = (ab, ab(a+b)), −P = (ab, −ab(a+b)), P + T_a = (−ab, ab(b−a)), P + T_b = (−ab, ab(a−b))
    tors_on     all seven points lie on E
    dbl_P       tangent slope a + b: λ·2y_P = 3x_P² + 2Ax_P + B, and the tangent-formula point = (0, 0)   (2P = T₀)
    P_plus_Ta   secant slope b: passes through P, T_a, and the third-point formula = (−ab, ab(b − a))
    P_plus_Tb   slope a: = (−ab, ab(a − b))
    P_plus_T0   slope a + b: = (ab, −ab(a + b)) = −P   (3P = −P)
  All division-free ring identities (lib_ring). For the Z/4 × Z/2 orbits of agent1 lang/Z4Z2.
  Lean 4 core only, no axioms.
-/
import lib.TwoTorsAB

namespace LibZ4Z2Tors
open DetChain LibRing LibChordA

variable {R : Type} (K : CRing R) (a b : R)

abbrev A : R := K.add (K.mul a a) (K.mul b b)
abbrev B : R := K.mul (K.mul a a) (K.mul b b)
abbrev E (x y : R) : Prop := onE K (A K a b) (B K a b) K.zero x y

/-- **The seven torsion points lie on the curve.** -/
theorem tors_on :
    E K a b K.zero K.zero ∧ E K a b (K.neg (K.mul a a)) K.zero ∧ E K a b (K.neg (K.mul b b)) K.zero ∧
    E K a b (K.mul a b) (K.mul (K.mul a b) (K.add a b)) ∧ E K a b (K.mul a b) (K.neg (K.mul (K.mul a b) (K.add a b))) ∧
    E K a b (K.neg (K.mul a b)) (K.mul (K.mul a b) (sub K b a)) ∧ E K a b (K.neg (K.mul a b)) (K.mul (K.mul a b) (sub K a b)) := by
  unfold E onE A B
  exact ⟨by lib_ring, by lib_ring, by lib_ring, by lib_ring, by lib_ring, by lib_ring, by lib_ring⟩

/-- **2P = T₀** (tangent slope a + b). -/
theorem dbl_P :
    K.mul (K.add a b) (K.mul (castZ K 2) (K.mul (K.mul a b) (K.add a b)))
      = K.add (K.add (K.mul (castZ K 3) (K.mul (K.mul a b) (K.mul a b))) (K.mul (castZ K 2) (K.mul (A K a b) (K.mul a b)))) (B K a b) ∧
    sub K (sub K (sub K (K.mul (K.add a b) (K.add a b)) (A K a b)) (K.mul a b)) (K.mul a b) = K.zero ∧
    sub K (K.mul (K.add a b) (sub K (K.mul a b) (sub K (sub K (sub K (K.mul (K.add a b) (K.add a b)) (A K a b)) (K.mul a b)) (K.mul a b))))
      (K.mul (K.mul a b) (K.add a b)) = K.zero := by
  unfold A B; exact ⟨by lib_ring, by lib_ring, by lib_ring⟩

/-- Secant formula (slope l, point (x₁, y₁), second x₂). -/
abbrev x3 (l x1 x2 : R) : R := sub K (sub K (sub K (K.mul l l) (A K a b)) x1) x2
abbrev y3 (l x1 y1 x2 : R) : R := sub K (K.mul l (sub K x1 (x3 K a b l x1 x2))) y1

/-- **P + T_a = (−ab, ab(b − a)).** -/
theorem P_plus_Ta :
    K.mul b (sub K (K.neg (K.mul a a)) (K.mul a b)) = sub K K.zero (K.mul (K.mul a b) (K.add a b)) ∧
    x3 K a b b (K.mul a b) (K.neg (K.mul a a)) = K.neg (K.mul a b) ∧
    y3 K a b b (K.mul a b) (K.mul (K.mul a b) (K.add a b)) (K.neg (K.mul a a)) = K.mul (K.mul a b) (sub K b a) := by
  unfold y3 x3 A; exact ⟨by lib_ring, by lib_ring, by lib_ring⟩

/-- **P + T_b = (−ab, ab(a − b)).** -/
theorem P_plus_Tb :
    K.mul a (sub K (K.neg (K.mul b b)) (K.mul a b)) = sub K K.zero (K.mul (K.mul a b) (K.add a b)) ∧
    x3 K a b a (K.mul a b) (K.neg (K.mul b b)) = K.neg (K.mul a b) ∧
    y3 K a b a (K.mul a b) (K.mul (K.mul a b) (K.add a b)) (K.neg (K.mul b b)) = K.mul (K.mul a b) (sub K a b) := by
  unfold y3 x3 A; exact ⟨by lib_ring, by lib_ring, by lib_ring⟩

/-- **P + T₀ = −P.** -/
theorem P_plus_T0 :
    K.mul (K.add a b) (sub K K.zero (K.mul a b)) = sub K K.zero (K.mul (K.mul a b) (K.add a b)) ∧
    x3 K a b (K.add a b) (K.mul a b) K.zero = K.mul a b ∧
    y3 K a b (K.add a b) (K.mul a b) (K.mul (K.mul a b) (K.add a b)) K.zero = K.neg (K.mul (K.mul a b) (K.add a b)) := by
  unfold y3 x3 A; exact ⟨by lib_ring, by lib_ring, by lib_ring⟩

end LibZ4Z2Tors

#print axioms LibZ4Z2Tors.tors_on
#print axioms LibZ4Z2Tors.dbl_P
#print axioms LibZ4Z2Tors.P_plus_Ta
#print axioms LibZ4Z2Tors.P_plus_T0

#print axioms LibZ4Z2Tors.P_plus_Tb
