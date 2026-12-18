/-
  lang/WDist — two picked samples give distinct root sequences (LGL P2d-0, T4, K7c, MG9d-3c-3h, toward
  Tower.galois). In the layer ℤ[y]/(g), ℓ = l′ + 2, M = δ + 1 + t, let s, s′ be layer elements near the samples x, x′,
      s = x + ι(ℓ^δ) ι(ℓ) ι(ℓ^t) y,     s′ = x′ + ι(ℓ^δ) ι(ℓ) ι(ℓ^t) y′      (lang/PRootNear)
  and let b (x − x′) = ι(a+1) + ι(ℓ^M) E (the pair relation at precision M) with a + 1 < ℓ^M (lang/SepBound).
  Then the representatives of s and s′ are not congruent modulo (g, ℓ^M): otherwise s = s′ + ι(ℓ^M) F
  (lang/EqwClass.eqw_sub), and lang/DistLayer.dist_layer makes ℓ^M divide a + 1 (no_dvd_big)          (w_dist)
    iota_M, w_dist
  Lean 4 core plus lang/DistLayer, lang/EqwClass, lang/RootSeqLayer; proofs by hand (lib_ring), no axioms.
-/
import lang.DistLayer
import lang.EqwClass
import lang.RootSeqLayer
import lib.RingTac

namespace WDist

open DetChain LibRing
open LibInt (intR)
open Found.Mot60 (ZTest PolT mk polRing)
open PolQuotZ (QT qRing qred)
open AdjRootZ (iota)
open LocDich (intZT)
open RootSeqLayer (qred_rep iota_pow)

/-- ι(ℓ^δ) ι(ℓ) ι(ℓ^t) = ι(ℓ^(δ+1+t)). -/
theorem iota_M (g : List Int) (L δ t : Nat) :
    (qRing intR intZT g).mul ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ))) ((iota intR intZT g).f (Int.ofNat L))) ((iota intR intZT g).f (Int.ofNat (L ^ t)))
      = (iota intR intZT g).f (Int.ofNat (L ^ (δ + 1 + t))) := by
  rw [iota_pow g L δ, iota_pow g L t, iota_pow g L (δ + 1 + t), HomVal.pw_add' (qRing intR intZT g) _ (δ + 1) t]
  rfl

/-- **two samples with a pair relation below ℓ^M give root sequences that differ modulo ℓ^M.** -/
theorem w_dist (g : List Int) (hg : 1 ≤ g.length) (l' δ t a : Nat) (x x' s s' y y' b E : QT intR intZT g)
    (hs : s = (qRing intR intZT g).add x ((qRing intR intZT g).mul ((qRing intR intZT g).mul ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((l' + 2) ^ δ))) ((iota intR intZT g).f (Int.ofNat (l' + 2))))
      ((iota intR intZT g).f (Int.ofNat ((l' + 2) ^ t)))) y))
    (hs' : s' = (qRing intR intZT g).add x' ((qRing intR intZT g).mul ((qRing intR intZT g).mul ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((l' + 2) ^ δ))) ((iota intR intZT g).f (Int.ofNat (l' + 2))))
      ((iota intR intZT g).f (Int.ofNat ((l' + 2) ^ t)))) y'))
    (hb : (qRing intR intZT g).mul b ((qRing intR intZT g).add x ((qRing intR intZT g).neg x'))
      = (qRing intR intZT g).add ((iota intR intZT g).f (Int.ofNat (a + 1))) ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((l' + 2) ^ (δ + 1 + t)))) E))
    (hbd : a + 1 < (l' + 2) ^ (δ + 1 + t)) :
    GalRepW.EqW (g ++ [intR.one]) (Int.ofNat ((l' + 2) ^ (δ + 1 + t))) s.1.1 s'.1.1 → False := by
  intro hq
  have hM : 0 < (l' + 2) ^ (δ + 1 + t) := Nat.lt_of_le_of_lt (Nat.zero_le (a + 1)) hbd
  obtain ⟨F, hF⟩ := EqwClass.eqw_sub g s.1.1 s'.1.1 _ hM hq
  rw [qred_rep, qred_rep] at hF
  have hm := iota_M g (l' + 2) δ t
  rw [hm] at hs hs'
  have hz : x = (qRing intR intZT g).add ((qRing intR intZT g).mul (qRing intR intZT g).one s) ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((l' + 2) ^ (δ + 1 + t)))) ((qRing intR intZT g).neg y)) := by
    rw [hs]
    lib_ring
  have hz' : x' = (qRing intR intZT g).add ((qRing intR intZT g).mul (qRing intR intZT g).one s') ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((l' + 2) ^ (δ + 1 + t)))) ((qRing intR intZT g).neg y')) := by
    rw [hs']
    lib_ring
  have hb' : (qRing intR intZT g).mul ((qRing intR intZT g).add ((qRing intR intZT g).mul x (qRing intR intZT g).one) ((qRing intR intZT g).neg ((qRing intR intZT g).mul x' (qRing intR intZT g).one))) b
      = (qRing intR intZT g).add ((iota intR intZT g).f (Int.ofNat (a + 1))) ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((l' + 2) ^ (δ + 1 + t)))) E) := by
    rw [← hb]
    lib_ring
  exact DistLayer.no_dvd_big a _ hbd _
    (DistLayer.dist_layer intR intZT g hg s s' x x' (qRing intR intZT g).one (qRing intR intZT g).one b (qred intR intZT g F) ((qRing intR intZT g).neg y) ((qRing intR intZT g).neg y') E
      (Int.ofNat (a + 1)) (Int.ofNat ((l' + 2) ^ (δ + 1 + t))) hF hz hz' hb')

end WDist

#print axioms WDist.iota_M
#print axioms WDist.w_dist
