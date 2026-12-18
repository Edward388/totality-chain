/-
  lang/PRootX — a root sequence of any integer polynomial P in a layer, from one approximate root and the Bézout
  identity of P (LGL P2d-0, T4, K7c, MG9d-3c-3h: the picked conjugates of lang/WPickC are approximate roots of the
  layer polynomial w, which has the Bézout identity of lang/FacDerBez; toward Tower.galois). In the layer ℤ[y]/(g),
  ℓ = l′ + 2 prime, d = ℓ^δ w with ℓ ∤ w, let
      P(x) = ι(ℓ^(2δ+1)) E₀     and     A P + B P′ = d + ℓ^(2δ+1) E   (LocFirst.HB, in polRing over ℤ).
  Evaluating the Bézout identity at x through ι (lang/FactorRoot.EV, lang/SepUnit.derivP_map), lang/RootInit.root_seq
  and lang/RootSeqInv.rootseq_of_inv give AlgClos.RootSeq ℓ P (g ++ [1]) r with r 0 = x (p_root_x); the same steps
  as lang/RootLayer.root_layer at an arbitrary point instead of the generator.
    p_root_x
  Lean 4 core plus lang/RootLayer, lang/RootSeqInv, lang/FactorRoot; proofs by hand, no axioms.
-/
import lang.RootLayer
import lang.RootSeqInv
import lang.FactorRoot

namespace PRootX

open DetChain LibRing LibPoly HenselPoly
open LibInt (intR)
open Found.Mot60 (ZTest PolT mk polRing)
open PolQuotZ (QT qRing qred)
open AdjRootZ (iota)
open LocDich (intZT)
open LocFirst (HB)

/-- **an approximate root modulo ℓ^(2δ+1) of a polynomial with the Bézout identity starts a root sequence.** -/
theorem p_root_x (l' : Nat) (hp : ∀ d, d ∣ (l' + 1 + 1) → d = 1 ∨ d = l' + 1 + 1) (δ w : Nat)
    (hnd : FTAChain.Dv (l' + 1 + 1) w → False) (g P A B E : List Int) (x E0 : QT intR intZT g)
    (hv : ev (qRing intR intZT g) (P.map (iota intR intZT g).f) x
      = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((l' + 1 + 1) ^ (δ + δ + 1)))) E0)
    (hB : HB l' δ w P A B E) :
    Exists fun r : Nat → List Int => AlgClos.RootSeq (l' + 1 + 1) P (g ++ [intR.one]) r ∧ r 0 = x.1.1 := by
  obtain ⟨a', k', hu⟩ := ValSplit.unit_mod (l' + 1 + 1) w hp hnd
  have hv' := hv
  rw [RootLayer.iota_M0 g l' δ] at hv'
  have hBx := congrArg (FactorRoot.EV intR (qRing intR intZT g) (iota intR intZT g) intZT x) hB
  rw [FactorRoot.EV_add, FactorRoot.EV_add, FactorRoot.EV_mul, FactorRoot.EV_mul, FactorRoot.EV_mul,
    FactorRoot.EV_C, FactorRoot.EV_C, FactorRoot.EV_mk, FactorRoot.EV_mk, FactorRoot.EV_mk, FactorRoot.EV_mk,
    FactorRoot.EV_mk] at hBx
  have hb : (qRing intR intZT g).add ((qRing intR intZT g).mul (ev (qRing intR intZT g) (A.map (iota intR intZT g).f) x)
        (ev (qRing intR intZT g) (P.map (iota intR intZT g).f) x))
      ((qRing intR intZT g).mul (ev (qRing intR intZT g) (B.map (iota intR intZT g).f) x)
        (ev (qRing intR intZT g) (derivP (qRing intR intZT g) (P.map (iota intR intZT g).f)) x))
      = (qRing intR intZT g).add ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((l' + 1 + 1) ^ δ)))
          ((iota intR intZT g).f (Int.ofNat w)))
        ((qRing intR intZT g).mul ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((l' + 1 + 1) ^ δ)))
          ((qRing intR intZT g).mul (qRing intR intZT g).one
            ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((l' + 1 + 1) ^ δ)))
              ((iota intR intZT g).f (Int.ofNat (l' + 1 + 1)))))) (ev (qRing intR intZT g) (E.map (iota intR intZT g).f) x)) := by
    rw [SepUnit.derivP_map intR (qRing intR intZT g) (iota intR intZT g) P, ← RootLayer.iota_M0 g l' δ,
      ← (iota intR intZT g).mul]
    exact hBx
  have hw : (qRing intR intZT g).add ((qRing intR intZT g).mul ((iota intR intZT g).f a') ((iota intR intZT g).f (Int.ofNat w)))
      ((qRing intR intZT g).mul ((iota intR intZT g).f k') ((iota intR intZT g).f (Int.ofNat (l' + 1 + 1))))
      = (qRing intR intZT g).one := by
    rw [← (iota intR intZT g).mul, ← (iota intR intZT g).mul, ← (iota intR intZT g).add, ← (iota intR intZT g).one]
    exact congrArg (iota intR intZT g).f hu
  exact ⟨_, RootSeqInv.rootseq_of_inv (l' + 1 + 1) δ g P _ _
    (RootInit.root_seq (qRing intR intZT g) (P.map (iota intR intZT g).f) x _ _ _ _ _ _ _ _ _ _ hv' hb hw), rfl⟩

end PRootX

#print axioms PRootX.p_root_x
