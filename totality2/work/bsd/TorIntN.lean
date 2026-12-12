/-
  bsd/TorIntN.lean — T39 goal G906a4-3b‴ (integer form of the E[2]-translation bound, T = (±n, 0)).
  On E_n : y² = x³ − n²x, translation by T = (n, 0) is x′ = n + 2n²/(x − n) (bsd/TorTrans with e₁ = n, A = 2n²), i.e.
  for x = u/d²:  x′ = n(u + nd²)/(u − nd²). With x′ = U/D² in lowest terms (s·U + t·D = 1) the cross-multiplied
  relation U·(u − nd²) = n(u + nd²)·D² forces
      D² ∣ u − nd²     and     U ∣ n(u + nd²),
  so |U|, D² ≤ (|n| + n²)·H(P) (T = (−n, 0): n ↦ −n). The general step is
    cross_div   U·a = b·D², s·U + t·D = 1  ⇒  D² ∣ a  ∧  U ∣ b
  (bsd/TorInt.tor0_den, tor0_num are the case a = u, b = −n²d²).
    torN_den, torN_num
  Lean 4 core plus bsd/TorInt.
-/
import bsd.TorInt

namespace TorIntN
open LibGcd GcdDbl TorInt

theorem cross_div (U D a b s t : Int) (hc : s * U + t * D = 1) (h : U * a = b * (D * D)) :
    IDv (D * D) a ∧ IDv U b := by
  have c2 := cop_sq U D s t hc
  constructor
  · have hd : IDv (D * D) (U * a) := ⟨b, by rw [h]; lib_int⟩
    exact gauss_l (D * D) U a (t * t) (s * s * U + 2 * s * t * D)
      (by rw [show t * t * (D * D) + (s * s * U + 2 * s * t * D) * U
            = (s * s * U + 2 * s * t * D) * U + t * t * (D * D) by lib_int]; exact c2) hd
  · have hd : IDv U ((D * D) * b) := ⟨a, by rw [show (D * D) * b = b * (D * D) by lib_int, ← h]⟩
    exact gauss_l U (D * D) b (s * s * U + 2 * s * t * D) (t * t) c2 hd

theorem torN_den (u d n U D s t : Int) (hc : s * U + t * D = 1)
    (h : U * (u - n * (d * d)) = n * (u + n * (d * d)) * (D * D)) : IDv (D * D) (u - n * (d * d)) :=
  (cross_div U D _ _ s t hc h).1

theorem torN_num (u d n U D s t : Int) (hc : s * U + t * D = 1)
    (h : U * (u - n * (d * d)) = n * (u + n * (d * d)) * (D * D)) : IDv U (n * (u + n * (d * d))) :=
  (cross_div U D _ _ s t hc h).2

end TorIntN

#print axioms TorIntN.cross_div
#print axioms TorIntN.torN_den
#print axioms TorIntN.torN_num
