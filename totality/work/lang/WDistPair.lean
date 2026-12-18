/-
  lang/WDistPair — the root sequences started at two picked samples are distinct (LGL P2d-0, T4, K7c, MG9d-3c-3h,
  toward Tower.galois). If the terms of r represent x + ι(ℓ^δ) ι(ℓ) ι(ℓ^s) y_N and those of r′ represent
  x′ + ι(ℓ^δ) ι(ℓ) ι(ℓ^s) y′_N (lang/WRootNear), and the samples satisfy the pair relation
      b (x − x′) = ι(a+1) + ι(ℓ^(δ+1+s+k)) E      with a + 1 < ℓ^(δ+1+s)      (lang/SepBound)
  then b (x − x′) = ι(a+1) + ι(ℓ^(δ+1+s)) (ι(ℓ^k) E) (low_prec) and lang/WDist.w_dist at level N = δ + 1 + s shows
  AlgClos.DistinctSeq ℓ (g ++ [1]) r r′ (w_dist_pair).
    low_prec, w_dist_pair
  Lean 4 core plus lang/WDist; proofs by hand (lib_ring), no axioms.
-/
import lang.WDist

namespace WDistPair

open DetChain LibRing
open LibInt (intR)
open PolQuotZ (QT qRing qred)
open AdjRootZ (iota)
open LocDich (intZT)
open RootSeqLayer (iota_pow)

/-- the pair relation at a higher precision gives it at a lower one. -/
theorem low_prec (g : List Int) (L M k a : Nat) (u b E : QT intR intZT g)
    (hb : (qRing intR intZT g).mul b u = (qRing intR intZT g).add ((iota intR intZT g).f (Int.ofNat (a + 1))) ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ (M + k)))) E)) :
    (qRing intR intZT g).mul b u = (qRing intR intZT g).add ((iota intR intZT g).f (Int.ofNat (a + 1)))
      ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ M))) ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ k))) E)) := by
  rw [hb, iota_pow g L (M + k), iota_pow g L M, iota_pow g L k, HomVal.pw_add' (qRing intR intZT g) _ M k]
  exact congrArg ((qRing intR intZT g).add ((iota intR intZT g).f (Int.ofNat (a + 1)))) ((qRing intR intZT g).mul_assoc _ _ _)

/-- **the root sequences from two samples with a pair relation are distinct.** -/
theorem w_dist_pair (g : List Int) (hg : 1 ≤ g.length) (l' δ s k a : Nat) (x x' b E : QT intR intZT g)
    (r r' : Nat → List Int)
    (hr : (∀ N, Exists fun s0 : QT intR intZT g => r N = s0.1.1 ∧ Exists fun y : QT intR intZT g =>
      s0 = (qRing intR intZT g).add x ((qRing intR intZT g).mul ((qRing intR intZT g).mul ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((l' + 1 + 1) ^ δ))) ((iota intR intZT g).f (Int.ofNat (l' + 1 + 1))))
        ((iota intR intZT g).f (Int.ofNat ((l' + 1 + 1) ^ s)))) y)))
    (hr' : (∀ N, Exists fun s0 : QT intR intZT g => r' N = s0.1.1 ∧ Exists fun y : QT intR intZT g =>
      s0 = (qRing intR intZT g).add x' ((qRing intR intZT g).mul ((qRing intR intZT g).mul ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((l' + 1 + 1) ^ δ))) ((iota intR intZT g).f (Int.ofNat (l' + 1 + 1))))
        ((iota intR intZT g).f (Int.ofNat ((l' + 1 + 1) ^ s)))) y)))
    (hb : (qRing intR intZT g).mul b ((qRing intR intZT g).add x ((qRing intR intZT g).neg x'))
      = (qRing intR intZT g).add ((iota intR intZT g).f (Int.ofNat (a + 1))) ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((l' + 1 + 1) ^ (δ + 1 + s + k)))) E))
    (hbd : a + 1 < (l' + 1 + 1) ^ (δ + 1 + s)) :
    AlgClos.DistinctSeq (l' + 1 + 1) (g ++ [intR.one]) r r' := by
  refine ⟨δ + 1 + s, fun hq => ?_⟩
  obtain ⟨s0, h0, y, hy⟩ := hr (δ + 1 + s)
  obtain ⟨s1, h1, y', hy'⟩ := hr' (δ + 1 + s)
  rw [h0, h1] at hq
  exact WDist.w_dist g hg l' δ s a x x' s0 s1 y y' b ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((l' + 1 + 1) ^ k))) E) hy hy'
    (low_prec g (l' + 1 + 1) (δ + 1 + s) k a _ b E hb) hbd hq

end WDistPair

#print axioms WDistPair.low_prec
#print axioms WDistPair.w_dist_pair
