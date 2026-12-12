/-
  bsd/DescCase.lean — T39 goal G906a4-3b⁸: the halving step of the descent on E_n over the integers, in squared-height
  form. R = (u/d², v/d³) with s·u + t·d = 1, v² = u(u² − n²d⁴), 1 ≤ n²; x(2R) = N′/D′² after cancelling g (bsd/DblBound).
  If the reduced numerator obeys N′² ≤ b·M (M bounds u_P², d_P⁴ of the point P with 2R = P + T, T ∈ {O} ∪ E[2]:
  b = 1 for T = O, the constants of bsd/TorStep, TorStep2 otherwise), then
      u⁴ ≤ (8n⁴)²·b·M     and     (d²)⁴ ≤ (8n⁴)²·b·M,
  i.e. H(R)⁴ ≤ K·H(P)² with K = 64n⁸·b; bsd/DescComb.desc_M then gives the strict drop once H(P)² ≥ K + 1.
    desc_u, desc_d
  Lean 4 core plus bsd/DblBound, bsd/DescComb.
-/
import bsd.DblBound
import bsd.DescComb

namespace DescCase
open DetChain NSChain LibGcd LibInt IntOrd DyadicLarge

theorem desc_u (u d n v s t g N' b M : Int) (a c : Nat) (hb : s * u + t * d = 1)
    (hv : v * v = u * (u * u - n * n * (d * d * (d * d))))
    (hN : u * u + n * n * (d * d * (d * d)) = g * N') (hD : IDv g ((2 * v * d) * (2 * v * d)))
    (hN' : NN N') (hg : g = Int.ofNat a) (hc : 8 * (n * n * (n * n)) = Int.ofNat c) (hc0 : 0 < c)
    (hY : Le intR intCone (N' * N') (intR.mul b M)) :
    Le intR intCone ((u * u) * (u * u))
      (intR.mul (intR.mul (intR.mul (8 * (n * n * (n * n))) (8 * (n * n * (n * n)))) b) M) :=
  DescComb.chain4M intR intCone u N' M _ b (DblBound.dbl_u u d n v s t g N' a c hb hv hN hD hN' hg hc hc0) hY

theorem desc_d (u d n v s t g N' b M : Int) (a c : Nat) (hb : s * u + t * d = 1)
    (hv : v * v = u * (u * u - n * n * (d * d * (d * d))))
    (hN : u * u + n * n * (d * d * (d * d)) = g * N') (hD : IDv g ((2 * v * d) * (2 * v * d)))
    (hN' : NN N') (hg : g = Int.ofNat a) (hc : 8 * (n * n * (n * n)) = Int.ofNat c) (hc0 : 0 < c)
    (hn : Le intR intCone intR.one (intR.mul n n)) (hY : Le intR intCone (N' * N') (intR.mul b M)) :
    Le intR intCone (((d * d) * (d * d)) * ((d * d) * (d * d)))
      (intR.mul (intR.mul (intR.mul (8 * (n * n * (n * n))) (8 * (n * n * (n * n)))) b) M) :=
  DescComb.chain4M intR intCone (d * d) N' M _ b (DblBound.dbl_d u d n v s t g N' a c hb hv hN hD hN' hg hc hc0 hn) hY

end DescCase

#print axioms DescCase.desc_u
#print axioms DescCase.desc_d
