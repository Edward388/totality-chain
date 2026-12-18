/-
  lang/PRootNear — the root sequence from an approximate root stays near it (LGL P2d-0, T4, K7c, MG9d-3c-3h: distinct
  root sequences from distinct picked conjugates, toward Tower.galois). As in lang/PRootX, with
      P(x) = ι(ℓ^(2δ+1)) E₀,   E₀ = T e,     A P + B P′ = d + ℓ^(2δ+1) E,   d = ℓ^δ w, ℓ ∤ w,
  the Newton sequence of lang/RootInit.root_seq gives a root sequence r of P with r 0 = x, and by
  lang/NewtonNear.near each r N is the representative of a layer element s with s = x + ι(ℓ^δ) ι(ℓ) T y. With
  T = ι(ℓ^t) the sequence stays within ℓ^(δ+1+t) of x (p_root_near).
    p_root_near
  Lean 4 core plus lang/PRootX, lang/NewtonNear; proofs by hand, no axioms.
-/
import lang.PRootX
import lang.NewtonNear

namespace PRootNear

open DetChain LibRing LibPoly HenselPoly
open LibInt (intR)
open Found.Mot60 (ZTest PolT mk polRing)
open PolQuotZ (QT qRing qred)
open AdjRootZ (iota)
open LocDich (intZT)
open LocFirst (HB)

/-- **the root sequence from an approximate root stays within ι(ℓ^δ) ι(ℓ) T of it.** -/
theorem p_root_near (l' : Nat) (hp : ∀ d, d ∣ (l' + 1 + 1) → d = 1 ∨ d = l' + 1 + 1) (δ w : Nat)
    (hnd : FTAChain.Dv (l' + 1 + 1) w → False) (g P A B E : List Int) (x E0 T e : QT intR intZT g)
    (hv : ev (qRing intR intZT g) (P.map (iota intR intZT g).f) x
      = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((l' + 1 + 1) ^ (δ + δ + 1)))) E0)
    (hE : E0 = (qRing intR intZT g).mul T e) (hB : HB l' δ w P A B E) :
    Exists fun r : Nat → List Int => AlgClos.RootSeq (l' + 1 + 1) P (g ++ [intR.one]) r ∧ r 0 = x.1.1 ∧
      ∀ N, Exists fun s : QT intR intZT g => r N = s.1.1 ∧ Exists fun y : QT intR intZT g =>
        s = (qRing intR intZT g).add x ((qRing intR intZT g).mul ((qRing intR intZT g).mul ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((l' + 1 + 1) ^ δ)))
          ((iota intR intZT g).f (Int.ofNat (l' + 1 + 1)))) T) y) := by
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
  have hR := RootInit.root_seq (qRing intR intZT g) (P.map (iota intR intZT g).f) x _ _ _ _ _ _ _ _ _ _ hv' hb hw
  refine ⟨_, RootSeqInv.rootseq_of_inv (l' + 1 + 1) δ g P _ _ hR, rfl, fun N => ⟨_, rfl, ?_⟩⟩
  exact NewtonNear.near (qRing intR intZT g) _ _ _ _ _ _ T _ ⟨e, hE⟩ N

end PRootNear

#print axioms PRootNear.p_root_near
