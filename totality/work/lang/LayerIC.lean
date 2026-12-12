/-
  lang/LayerIC — Dedekind's criterion makes the layer ℤ[y]/(G) integrally closed at ℓ (LGL P2d-0, T4, Tr23f-3g,
  K7c, MG8-e4: lang/IntClosedA with all its ring hypotheses discharged in R = ℤ[y]/(G)). Let ℓ = j + 2 be prime,
  G = (g0 :: gs) ++ [1], φ = p ++ [1] with φ̄ irreducible over 𝔽_ℓ, and suppose
      G = φ^(e′+1) + ℓ F   in ℤ[y],                    the remainder of F modulo φ is ≢ 0 (mod ℓ)
  (Dedekind's condition φ̄ ∤ F̄, as the Boolean test LayerM.inM). If z ∈ R and z/ℓ is integral, in the homogenised
  form z^n + c_0 ℓ z^(n−1) + … + c_(n−1) ℓ^n = ℓ^n c (lang/HomVal.hq), then z ∈ ℓ R (layer_int_closed).
  The hypotheses of IntClosedA.int_closed come from: t^(e′+1) + ℓ F(θ) = 0 (the class of G is 0, qred_pw),
  F(θ) a unit modulo (ℓ, t) and the test (lang/LayerU.out_unit, lang/LayerM.in_ideal), ℓ not a zero divisor and
  1 ∉ ℓ R (lang/ScalarQ).
    qred_pw, layer_int_closed
  Lean 4 core plus lang/LayerU, lang/IntClosedA, lang/NormZero; proofs by hand, no axioms.
-/
import lang.LayerU
import lang.IntClosedA
import lang.NormZero

namespace LayerIC

open DetChain LibRing
open LibInt (intR)
open Found.Mot60 (ZTest PolT mk polRing)
open PolQuotZ (QT qRing qred Gm)
open AdjRootZ (iota qred_add qred_mul)
open LocDich (intZT)

/-- reduction modulo G commutes with powers. -/
theorem qred_pw {R : Type} (K : CRing R) (Z : ZTest K) (h : List R) (x : PolT K Z) : ∀ n,
    qred K Z h (pw (polRing K Z) x n) = pw (qRing K Z h) (qred K Z h x) n
  | 0 => rfl
  | n + 1 => by
    show qred K Z h ((polRing K Z).mul (pw (polRing K Z) x n) x)
      = (qRing K Z h).mul (pw (qRing K Z h) (qred K Z h x) n) (qred K Z h x)
    rw [qred_mul, qred_pw K Z h x n]

/-- **Dedekind's criterion: the layer ℤ[y]/(G) is integrally closed at ℓ.** -/
theorem layer_int_closed (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (g0 : Int) (gs p F : List Int) (e' : Nat)
    (hI : ResField.Irr (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (p.map (IntRed.rho (j + 1)).f))
    (hG : Gm intR intZT (g0 :: gs) = (polRing intR intZT).add
      (pw (polRing intR intZT) (mk intR intZT (p ++ [intR.one])) (e' + 1))
      ((polRing intR intZT).mul (mk intR intZT [Int.ofNat (j + 1 + 1)]) (mk intR intZT F)))
    (hF : LayerM.inM j (g0 :: gs) p (qred intR intZT (g0 :: gs) (mk intR intZT F)) = false)
    (z c c0 : QT intR intZT (g0 :: gs)) (cs : List (QT intR intZT (g0 :: gs)))
    (hint : HomVal.hq (qRing intR intZT (g0 :: gs)) z ((iota intR intZT (g0 :: gs)).f (Int.ofNat (j + 1 + 1))) 0
        (c0 :: cs) (qRing intR intZT (g0 :: gs)).one
      = (qRing intR intZT (g0 :: gs)).mul
        (pw (qRing intR intZT (g0 :: gs)) ((iota intR intZT (g0 :: gs)).f (Int.ofNat (j + 1 + 1))) (cs.length + 1)) c) :
    Exists fun a : QT intR intZT (g0 :: gs) =>
      z = (qRing intR intZT (g0 :: gs)).mul ((iota intR intZT (g0 :: gs)).f (Int.ofNat (j + 1 + 1))) a := by
  obtain ⟨U0, V0, W0, hBF⟩ := LayerU.out_unit j hpr (g0 :: gs) p hI _ hF
  have e := congrArg (qred intR intZT (g0 :: gs)) hG
  rw [NormZero.qred_G, qred_add, qred_mul, qred_pw] at e
  exact IntClosedA.int_closed (qRing intR intZT (g0 :: gs)) (qred intR intZT (g0 :: gs) (mk intR intZT (p ++ [intR.one])))
    (qred intR intZT (g0 :: gs) (mk intR intZT F)) ((iota intR intZT (g0 :: gs)).f (Int.ofNat (j + 1 + 1)))
    U0 V0 W0 z c c0 e' cs e.symm hBF
    (LayerM.inM j (g0 :: gs) p) (LayerM.in_ideal j (g0 :: gs) p)
    (fun y hy => LayerU.out_unit j hpr (g0 :: gs) p hI y hy)
    (fun x hx => ScalarQ.l_nzd (g0 :: gs) j x hx) (fun a ha => ScalarQ.one_not g0 gs j a ha) hint

end LayerIC

#print axioms LayerIC.qred_pw
#print axioms LayerIC.layer_int_closed
