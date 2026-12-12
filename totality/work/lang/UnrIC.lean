/-
  lang/UnrIC — layers G = φ^(e′+1) + ℓ with φ̄ irreducible are integrally closed (LGL P2d-0, T4, Tr23f-3g, K7c,
  MG8-g). For ℓ = j + 2 prime, G = (g0 :: gs) ++ [1] and φ = p ++ [1] with φ̄ irreducible over 𝔽_ℓ, if
      G = φ^(e′+1) + ℓ   in ℤ[y]
  then z/ℓ integral ⇒ z ∈ ℓ ℤ[y]/(G) (unr_int_closed). Here F = 1 is a unit, so the Bézout identity
  F·1 + t·0 = 1 + ℓ·0 of lang/IntClosedA is immediate. With e′ = 0 this covers every unramified layer: if Ḡ is
  irreducible, take φ = G − ℓ (φ̄ = Ḡ). The conjugates of θ then lie in the layer (K7c) for unramified layers.
    unr_int_closed
  Lean 4 core plus lang/LayerIC; proofs by hand (lib_ring), no axioms.
-/
import lang.LayerIC

namespace UnrIC

open DetChain LibRing
open LibInt (intR)
open Found.Mot60 (mk polRing)
open PolQuotZ (QT qRing qred Gm)
open AdjRootZ (iota qred_add qred_mul)
open LocDich (intZT)

/-- **G = φ^(e′+1) + ℓ with φ̄ irreducible: the layer is integrally closed at ℓ.** -/
theorem unr_int_closed (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (g0 : Int) (gs p : List Int) (e' : Nat)
    (hI : ResField.Irr (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (p.map (IntRed.rho (j + 1)).f))
    (hG : Gm intR intZT (g0 :: gs) = (polRing intR intZT).add
      (pw (polRing intR intZT) (mk intR intZT (p ++ [intR.one])) (e' + 1))
      ((polRing intR intZT).mul (mk intR intZT [Int.ofNat (j + 1 + 1)]) (polRing intR intZT).one))
    (z c c0 : QT intR intZT (g0 :: gs)) (cs : List (QT intR intZT (g0 :: gs)))
    (hint : HomVal.hq (qRing intR intZT (g0 :: gs)) z ((iota intR intZT (g0 :: gs)).f (Int.ofNat (j + 1 + 1))) 0
        (c0 :: cs) (qRing intR intZT (g0 :: gs)).one
      = (qRing intR intZT (g0 :: gs)).mul
        (pw (qRing intR intZT (g0 :: gs)) ((iota intR intZT (g0 :: gs)).f (Int.ofNat (j + 1 + 1))) (cs.length + 1)) c) :
    Exists fun a : QT intR intZT (g0 :: gs) =>
      z = (qRing intR intZT (g0 :: gs)).mul ((iota intR intZT (g0 :: gs)).f (Int.ofNat (j + 1 + 1))) a := by
  have e := congrArg (qred intR intZT (g0 :: gs)) hG
  rw [NormZero.qred_G, qred_add, qred_mul, LayerIC.qred_pw] at e
  have hBF : (qRing intR intZT (g0 :: gs)).add
      ((qRing intR intZT (g0 :: gs)).mul (qRing intR intZT (g0 :: gs)).one (qRing intR intZT (g0 :: gs)).one)
      ((qRing intR intZT (g0 :: gs)).mul (qred intR intZT (g0 :: gs) (mk intR intZT (p ++ [intR.one])))
        (qRing intR intZT (g0 :: gs)).zero)
      = (qRing intR intZT (g0 :: gs)).add (qRing intR intZT (g0 :: gs)).one
        ((qRing intR intZT (g0 :: gs)).mul ((iota intR intZT (g0 :: gs)).f (Int.ofNat (j + 1 + 1)))
          (qRing intR intZT (g0 :: gs)).zero) := by
    lib_ring
  exact IntClosedA.int_closed (qRing intR intZT (g0 :: gs)) (qred intR intZT (g0 :: gs) (mk intR intZT (p ++ [intR.one])))
    (qRing intR intZT (g0 :: gs)).one ((iota intR intZT (g0 :: gs)).f (Int.ofNat (j + 1 + 1)))
    (qRing intR intZT (g0 :: gs)).one (qRing intR intZT (g0 :: gs)).zero (qRing intR intZT (g0 :: gs)).zero
    z c c0 e' cs e.symm hBF
    (LayerM.inM j (g0 :: gs) p) (LayerM.in_ideal j (g0 :: gs) p)
    (fun y hy => LayerU.out_unit j hpr (g0 :: gs) p hI y hy)
    (fun x hx => ScalarQ.l_nzd (g0 :: gs) j x hx) (fun a ha => ScalarQ.one_not g0 gs j a ha) hint

end UnrIC

#print axioms UnrIC.unr_int_closed
