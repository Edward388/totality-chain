/-
  bsd/DblBound.lean — T39 goal G906a4-3b′: the doubling height bound on E_n : y² = x³ − n²x in the integer model.
  For R = (u/d², v/d³) with s·u + t·d = 1 and v² = u(u² − n²d⁴), x(2R) = N/(2vd)², N = u² + n²d⁴. If g divides
  both N = g·N′ and (2vd)² (g = the cancelled common factor, N′ ≥ 0 the reduced numerator), then
      u² ≤ 8n⁴·N′    and (when 1 ≤ n²)    d⁴ ≤ 8n⁴·N′,
  i.e. H(R)² ≤ 8n⁴·H(2R) for H(u/d²) = max(|u|, d²). Combines bsd/GcdDbl2 (g ∣ 8n⁴), bsd/DescInt (divisor ≤ number,
  cancellation) and bsd/DblLow (u² ≤ N, d⁴ ≤ N) over the integer cone ns/IntOrd.intCone.
    canc_8      N ≤ 8n⁴·N′
    dbl_u, dbl_d
  Lean 4 core plus bsd/GcdDbl2, bsd/DescInt, bsd/DblLow.
-/
import bsd.GcdDbl2
import bsd.DescInt
import bsd.DblLow

namespace DblBound
open DetChain NSChain LibGcd LibInt IntOrd DyadicLarge

theorem canc_8 (u d n v s t g N' : Int) (a c : Nat) (hb : s * u + t * d = 1)
    (hv : v * v = u * (u * u - n * n * (d * d * (d * d))))
    (hN : u * u + n * n * (d * d * (d * d)) = g * N') (hD : IDv g ((2 * v * d) * (2 * v * d)))
    (hN' : NN N') (hg : g = Int.ofNat a) (hc : 8 * (n * n * (n * n)) = Int.ofNat c) (hc0 : 0 < c) :
    Le intR intCone (u * u + n * n * (d * d * (d * d))) (intR.mul (8 * (n * n * (n * n))) N') := by
  have h1 : IDv g (u * u + n * n * (d * d * (d * d))) := ⟨N', hN⟩
  have h8 := GcdDbl2.gcd_dbl_sq u d n v s t g hb hv h1 hD
  rw [hg, hc] at h8
  have le := DescInt.int_dvd_le h8 hc0
  rw [← hg, ← hc] at le
  exact DescInt.canc_le _ g N' _ hN hN' le

theorem dbl_u (u d n v s t g N' : Int) (a c : Nat) (hb : s * u + t * d = 1)
    (hv : v * v = u * (u * u - n * n * (d * d * (d * d))))
    (hN : u * u + n * n * (d * d * (d * d)) = g * N') (hD : IDv g ((2 * v * d) * (2 * v * d)))
    (hN' : NN N') (hg : g = Int.ofNat a) (hc : 8 * (n * n * (n * n)) = Int.ofNat c) (hc0 : 0 < c) :
    Le intR intCone (u * u) (intR.mul (8 * (n * n * (n * n))) N') :=
  le_trans' intR intCone _ _ _ (DblLow.u_le intR intCone n u (d * d))
    (canc_8 u d n v s t g N' a c hb hv hN hD hN' hg hc hc0)

theorem dbl_d (u d n v s t g N' : Int) (a c : Nat) (hb : s * u + t * d = 1)
    (hv : v * v = u * (u * u - n * n * (d * d * (d * d))))
    (hN : u * u + n * n * (d * d * (d * d)) = g * N') (hD : IDv g ((2 * v * d) * (2 * v * d)))
    (hN' : NN N') (hg : g = Int.ofNat a) (hc : 8 * (n * n * (n * n)) = Int.ofNat c) (hc0 : 0 < c)
    (hn : Le intR intCone intR.one (intR.mul n n)) :
    Le intR intCone ((d * d) * (d * d)) (intR.mul (8 * (n * n * (n * n))) N') :=
  le_trans' intR intCone _ _ _ (DblLow.e_le intR intCone n u (d * d) hn)
    (canc_8 u d n v s t g N' a c hb hv hN hD hN' hg hc hc0)

end DblBound

#print axioms DblBound.canc_8
#print axioms DblBound.dbl_u
#print axioms DblBound.dbl_d
