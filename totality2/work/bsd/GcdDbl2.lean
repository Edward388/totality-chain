/-
  bsd/GcdDbl2.lean — T39 goal G906a4-2 (part b): the cancellation in x(2R) = N/(2vd)² itself is bounded by 8n⁴.
  With u, d coprime (s·u + t·d = 1), v² = u(u² − n²d⁴) and N = u² + n²d⁴: every common divisor g of N and the
  denominator (2vd)² divides 8n⁴ (the square needs no gcd-of-squares lemma: (2vd)² = d·d·4v², the two factors d are
  peeled with GcdDbl.peel and 4v² = 4u(u² − n²d⁴) is handled as in GcdDbl.gcd_dbl). With bsd/DblLow (N ≥ H(R)²)
  this gives H(R)² ≤ 8n⁴·H(2R) for the naive height of the reduced fraction.
    gcd_dbl_sq
  Lean 4 core plus bsd/GcdDbl.
-/
import bsd.GcdDbl

namespace GcdDbl2
open LibGcd GcdDbl

theorem gcd_dbl_sq (u d n v s t g : Int) (hb : s * u + t * d = 1)
    (hv : v * v = u * (u * u - n * n * (d * d * (d * d))))
    (h1 : IDv g (u * u + n * n * (d * d * (d * d)))) (h2 : IDv g ((2 * v * d) * (2 * v * d))) :
    IDv g (8 * (n * n * (n * n))) := by
  have p := fun Y (hY : IDv g (d * Y)) => peel u d n s t g Y hb h1 hY
  have hvv : IDv g (4 * (v * v)) := p _ (p _ (idv_eq h2 (by lib_int)))
  have h4 : IDv g (4 * (u * (u * u - n * n * (d * d * (d * d))))) := by
    rw [← hv]; exact hvv
  have z := idv_lin h1 h4 (8 * (n * n) * (d * d * (d * d)) - 4 * (u * u)) u
  have z8 : IDv g (d * (d * (d * (d * (d * (d * (d * (d * (8 * (n * n * (n * n))))))))))) :=
    idv_eq z (by lib_int)
  exact p _ (p _ (p _ (p _ (p _ (p _ (p _ (p _ z8)))))))

end GcdDbl2

#print axioms GcdDbl2.gcd_dbl_sq
