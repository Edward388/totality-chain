/-
  bsd/GcdDbl.lean — T39 (goal G906a4-2): the cancellation in the doubling formula on E_n is bounded by 8n⁴.
  In the integer model x(R) = u/d², y(R) = v/d³ with s·u + t·d = 1 (u, d coprime) and v² = u(u² − n²d⁴),
      x(2R) = (N / (2vd))²,   N = u² + n²d⁴,
  and every common divisor g of N and 2vd divides 8n⁴. Since N² ≥ max(u⁴, d⁸), this gives the height inequality
  H(R)⁴ ≤ (8n⁴)²·H(2R) for H(u/d²) = max(|u|, d²) (G906a4-2, the doubling half of the descent).
    idv_eq     transport along an equality
    coprimeN   s²N + W·d = 1   (W = −s²n²d³ + 2stu + t²d)
    peel       g ∣ N, g ∣ d·Y ⇒ g ∣ Y
    gcd_dbl    the statement above
  Lean 4 core plus lib/Gcd (IDv, idv_lin), lib/IntRing (lib_int).
-/
import lib.Gcd

namespace GcdDbl
open LibGcd

theorem idv_eq {g A B : Int} (h : IDv g A) (e : A = B) : IDv g B := e ▸ h

theorem coprimeN (u d n s t : Int) (hb : s * u + t * d = 1) :
    s * s * (u * u + n * n * (d * d * (d * d)))
      + (-(s * s * (n * n) * (d * d * d)) + 2 * s * t * u + t * t * d) * d = 1 := by
  have e : s * s * (u * u + n * n * (d * d * (d * d)))
      + (-(s * s * (n * n) * (d * d * d)) + 2 * s * t * u + t * t * d) * d = (s * u + t * d) * (s * u + t * d) := by lib_int
  rw [e, hb]
  all_goals lib_int

theorem peel (u d n s t g Y : Int) (hb : s * u + t * d = 1) (h1 : IDv g (u * u + n * n * (d * d * (d * d))))
    (hY : IDv g (d * Y)) : IDv g Y := by
  have l := idv_lin h1 hY (s * s * Y) (-(s * s * (n * n) * (d * d * d)) + 2 * s * t * u + t * t * d)
  refine idv_eq l ?_
  have e : s * s * Y * (u * u + n * n * (d * d * (d * d)))
      + (-(s * s * (n * n) * (d * d * d)) + 2 * s * t * u + t * t * d) * (d * Y)
      = Y * (s * s * (u * u + n * n * (d * d * (d * d)))
        + (-(s * s * (n * n) * (d * d * d)) + 2 * s * t * u + t * t * d) * d) := by lib_int
  rw [e, coprimeN u d n s t hb]
  all_goals lib_int

theorem gcd_dbl (u d n v s t g : Int) (hb : s * u + t * d = 1)
    (hv : v * v = u * (u * u - n * n * (d * d * (d * d))))
    (h1 : IDv g (u * u + n * n * (d * d * (d * d)))) (h2 : IDv g (2 * v * d)) :
    IDv g (8 * (n * n * (n * n))) := by
  have h2v : IDv g (2 * v) := peel u d n s t g (2 * v) hb h1 (idv_eq h2 (by lib_int))
  have h4 : IDv g (4 * (u * (u * u - n * n * (d * d * (d * d))))) := by
    have l := idv_lin h2v h2v (2 * v) 0
    refine idv_eq l ?_
    rw [show 2 * v * (2 * v) + 0 * (2 * v) = 4 * (v * v) by lib_int, hv]
  have z := idv_lin h1 h4 (8 * (n * n) * (d * d * (d * d)) - 4 * (u * u)) u
  have z8 : IDv g (d * (d * (d * (d * (d * (d * (d * (d * (8 * (n * n * (n * n))))))))))) :=
    idv_eq z (by lib_int)
  have p := fun Y (hY : IDv g (d * Y)) => peel u d n s t g Y hb h1 hY
  exact p _ (p _ (p _ (p _ (p _ (p _ (p _ (p _ z8)))))))

end GcdDbl

#print axioms GcdDbl.idv_eq
#print axioms GcdDbl.coprimeN
#print axioms GcdDbl.peel
#print axioms GcdDbl.gcd_dbl
