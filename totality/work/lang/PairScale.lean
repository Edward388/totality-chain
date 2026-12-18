/-
  lang/PairScale — enlarging the pair constant (LGL P2d-0, T4, K7c, MG9d-3c-3h: the hypothesis hbig of
  lang/WRootsF.w_roots_f, toward Tower.galois). A pair relation b (s − s′) = ι(D+1) + ι(ℓ^N) E gives one with any
  multiple D′ + 1 = (D+1) k, namely (ι(k) b)(s − s′) = ι(D′+1) + ι(ℓ^N)(ι(k) E) (pair_scale). With
  D′ = D (2δ+1) + 2δ, i.e. D′ + 1 = (D+1)(2δ+1) (dp_eq), the root-bound exponent (D′+1)^tri(r+2) is at least 2δ+1:
  (D′+1)^tri(r+2) = 2δ + 1 + t (big_exp; pow_ge: (a+1)^(T+1) = (a+1) + t).
    pair_scale, dp_eq, pow_ge, big_exp
  Lean 4 core plus lang/RootFix, lang/HSplitE, lib/Semi (lib_nat); proofs by hand (lib_ring), no axioms.
-/
import lang.RootFix
import lang.HSplitE
import lib.Semi
import lib.RingTac

namespace PairScale

open DetChain LibRing
open LibInt (intR)
open Found.Mot60 (mk)
open PolQuotZ (QT qRing qred)
open AdjRootZ (iota)
open LocDich (intZT)
open HSplitD (tri)

/-- **a pair relation with constant D + 1 gives one with any multiple (D+1) k.** -/
theorem pair_scale (g : List Int) (j D D' k : Nat) (hD : D' + 1 = (D + 1) * k) (x y : QT intR intZT g) (N : Nat)
    (h : Exists fun b : QT intR intZT g => Exists fun E : QT intR intZT g =>
      (qRing intR intZT g).mul b ((qRing intR intZT g).add x ((qRing intR intZT g).neg y))
        = (qRing intR intZT g).add ((iota intR intZT g).f (Int.ofNat (D + 1)))
          ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((j + 2) ^ N))) E)) :
    Exists fun b : QT intR intZT g => Exists fun E : QT intR intZT g =>
      (qRing intR intZT g).mul b ((qRing intR intZT g).add x ((qRing intR intZT g).neg y))
        = (qRing intR intZT g).add ((iota intR intZT g).f (Int.ofNat (D' + 1)))
          ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((j + 2) ^ N))) E) := by
  obtain ⟨b, E, hb⟩ := h
  refine ⟨(qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat k)) b,
    (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat k)) E, ?_⟩
  rw [hD, RootFix.iota_nat_mul g (D + 1) k]
  calc (qRing intR intZT g).mul ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat k)) b)
        ((qRing intR intZT g).add x ((qRing intR intZT g).neg y))
      = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat k))
          ((qRing intR intZT g).mul b ((qRing intR intZT g).add x ((qRing intR intZT g).neg y))) := by lib_ring
    _ = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat k))
          ((qRing intR intZT g).add ((iota intR intZT g).f (Int.ofNat (D + 1)))
            ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((j + 2) ^ N))) E)) := by rw [hb]
    _ = _ := by lib_ring

/-- D (2δ+1) + 2δ + 1 = (D+1)(2δ+1). -/
theorem dp_eq (D δ : Nat) : D * (δ + δ + 1) + (δ + δ) + 1 = (D + 1) * (δ + δ + 1) := by lib_nat

/-- (a+1)^(T+1) = (a+1) + t. -/
theorem pow_ge (a T : Nat) : Exists fun t : Nat => (a + 1) ^ (T + 1) = a + 1 + t := by
  obtain ⟨c, hc⟩ := HSplitE.pow_form a T
  refine ⟨c * (a + 1), ?_⟩
  show (a + 1) ^ T * (a + 1) = a + 1 + c * (a + 1)
  rw [hc]
  lib_nat

/-- **with D′ = D (2δ+1) + 2δ the root-bound exponent is at least 2δ + 1.** -/
theorem big_exp (D δ r : Nat) :
    Exists fun t : Nat => (D * (δ + δ + 1) + (δ + δ) + 1) ^ tri (r + 1 + 1) = δ + δ + 1 + t := by
  obtain ⟨t, ht⟩ := pow_ge (D * (δ + δ + 1) + (δ + δ)) (tri (r + 1) + r)
  refine ⟨D * (δ + δ + 1) + t, ?_⟩
  show (D * (δ + δ + 1) + (δ + δ) + 1) ^ (tri (r + 1) + r + 1) = δ + δ + 1 + (D * (δ + δ + 1) + t)
  rw [ht]
  lib_nat

end PairScale

#print axioms PairScale.pair_scale
#print axioms PairScale.dp_eq
#print axioms PairScale.pow_ge
#print axioms PairScale.big_exp
