/-
  bsd/TorInt.lean — T39 goal G906a4-3b″ (integer form of the E[2]-translation bound, T = (0, 0)).
  On E_n : y² = x³ − n²x, x(P + (0,0)) = −n²/x(P). With x(P) = u/d² and x(P + (0,0)) = U/D² both in lowest terms
  (s·U + t·D = 1), the cross-multiplied relation U·u = −n²d²·D² forces
      D² ∣ u     and     U ∣ n²d²,
  so the denominator does not grow and the numerator is at most n²·d²: H(P + (0,0)) ≤ n²·H(P) (with DescInt).
    cop_sq      s·U + t·D = 1  ⇒  (s²U + 2stD)·U + t²·D² = 1
    gauss_l     a·x + b·y = 1, x ∣ y·z ⇒ x ∣ z   (and the symmetric use)
    tor0_den, tor0_num
  Lean 4 core plus lib/Gcd (IDv, idv_lin), lib/IntRing (lib_int), bsd/GcdDbl (idv_eq).
-/
import bsd.GcdDbl

namespace TorInt
open LibGcd GcdDbl

theorem cop_sq (U D s t : Int) (h : s * U + t * D = 1) :
    (s * s * U + 2 * s * t * D) * U + t * t * (D * D) = 1 := by
  have e : (s * s * U + 2 * s * t * D) * U + t * t * (D * D) = (s * U + t * D) * (s * U + t * D) := by lib_int
  rw [e, h]
  all_goals lib_int

/-- Gauss: if a·x + b·y = 1 and x ∣ y·z then x ∣ z. -/
theorem gauss_l (x y z a b : Int) (h : a * x + b * y = 1) (hd : IDv x (y * z)) : IDv x z := by
  have hx : IDv x (x * z) := ⟨z, rfl⟩
  have l := idv_lin hx hd (a) (b)
  refine idv_eq l ?_
  have e : a * (x * z) + b * (y * z) = (a * x + b * y) * z := by lib_int
  rw [e, h]
  all_goals lib_int

theorem tor0_den (u d n U D s t : Int) (hc : s * U + t * D = 1)
    (h : U * u = -(n * n * (d * d)) * (D * D)) : IDv (D * D) u := by
  have hd : IDv (D * D) (U * u) := ⟨-(n * n * (d * d)), by rw [h]; lib_int⟩
  exact gauss_l (D * D) U u (t * t) (s * s * U + 2 * s * t * D)
    (by rw [show t * t * (D * D) + (s * s * U + 2 * s * t * D) * U
          = (s * s * U + 2 * s * t * D) * U + t * t * (D * D) by lib_int]; exact cop_sq U D s t hc) hd

theorem tor0_num (u d n U D s t : Int) (hc : s * U + t * D = 1)
    (h : U * u = -(n * n * (d * d)) * (D * D)) : IDv U (n * n * (d * d)) := by
  have hd : IDv U ((D * D) * (n * n * (d * d))) := ⟨-u, by
    have e : (D * D) * (n * n * (d * d)) = -(-(n * n * (d * d)) * (D * D)) := by lib_int
    rw [e, ← h]
    lib_int⟩
  exact gauss_l U (D * D) (n * n * (d * d)) (s * s * U + 2 * s * t * D) (t * t) (cop_sq U D s t hc) hd

end TorInt

#print axioms TorInt.cop_sq
#print axioms TorInt.gauss_l
#print axioms TorInt.tor0_den
#print axioms TorInt.tor0_num
