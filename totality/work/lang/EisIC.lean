/-
  lang/EisIC — Eisenstein layers are integrally closed (LGL P2d-0, T4, Tr23f-3g, K7c, MG8-f; T3 ramified layers).
  Let ℓ = j + 2 be prime and G = (g0 :: gs) ++ [1] with
      G = x^(e′+1) + ℓ F   in ℤ[y],   deg F < deg G,   F(0) ≢ 0 (mod ℓ)
  (G Eisenstein). Then Dedekind's criterion holds with φ = x: x̄ is irreducible over 𝔽_ℓ (lin_irr: a monic linear
  polynomial over a field), and the remainder of F modulo x is F(0) (rem_x), so the test of lang/LayerM fails for F
  (eis_test). Hence z/ℓ integral ⇒ z ∈ ℓ ℤ[y]/(G) (eis_int_closed, lang/LayerIC).
    lin_irr, mul_x0, rem_x, allT_one, eis_test, eis_int_closed
  Lean 4 core plus lang/LayerIC, lang/FinFac, lang/SepIrr, lang/GaussDesc; proofs by hand (lib_int), no axioms.
-/
import lang.LayerIC
import lang.FinFac
import lang.SepIrr
import lang.GaussDesc
import lib.IntRing

namespace EisIC

open DetChain LibRing
open LibInt (intR)
open Found.Mot57 (coef)
open Found.Mot58 (addR scal mulR coef_add)
open Found.Mot60 (ZTest PolT mk polRing ext_mk)
open PolQuotZ (QT qRing qred red_short Gm)
open AdjRootZ (iota)
open LocDich (intZT)

/-- **a monic linear polynomial over a field is irreducible.** -/
theorem lin_irr {R : Type} (K : CRing R) (F : ResEuclid.FieldT K) (h10 : K.one = K.zero → False) (c : R) :
    ResField.Irr K F [c] :=
  SepIrr.irr_res K F [c] (FinFac.irr_of_nodiv K F h10 ([c] ++ [K.one]) 0
    ⟨rfl, fun i hi => match i, hi with
      | 0, h => absurd h (Nat.not_succ_le_zero _)
      | 1, h => absurd h (Nat.lt_irrefl _)
      | _ + 2, _ => rfl⟩
    (fun _ k _ hk _ => absurd hk (Nat.not_succ_le_zero k)))

/-- the constant coefficient of q · x is 0. -/
theorem mul_x0 : ∀ q : List Int, coef intR (mulR intR q ([0] ++ [intR.one])) 0 = 0
  | [] => rfl
  | a :: q => by
    show coef intR (addR intR (scal intR a [0, intR.one]) (intR.zero :: mulR intR q ([0] ++ [intR.one]))) 0 = 0
    rw [coef_add]
    show a * 0 + 0 = 0
    lib_int

/-- **the remainder modulo x is the constant coefficient.** -/
theorem rem_x (X : List Int) :
    Exists fun r0 : Int => (MonicDiv.divM intR [0] X).2 = [r0] ∧ coef intR X 0 = r0 := by
  have hl := MonicDiv.divM_len intR [0] X
  have he := MonicDiv.divM_ext intR [0] X 0
  cases hr : (MonicDiv.divM intR [0] X).2 with
  | nil =>
    rw [hr] at hl
    exact Nat.noConfusion hl
  | cons r0 rs =>
    cases rs with
    | cons _ t =>
      rw [hr] at hl
      exact Nat.noConfusion (Nat.succ.inj hl)
    | nil =>
      refine ⟨r0, rfl, ?_⟩
      rw [hr, coef_add, mul_x0] at he
      have he' : coef intR X 0 = 0 + r0 := he
      rw [he']
      lib_int

theorem allT_one (j : Nat) (r0 : Int) (h : IrrEx.redI j r0 = 0 → False) : LayerM.allT j [r0] = false := by
  show (Nat.beq (IrrEx.redI j r0) 0 && true) = false
  cases hr : IrrEx.redI j r0 with
  | zero => exact absurd hr h
  | succ n => rfl

/-- **the remainder test of lang/LayerM fails for F when F(0) ≢ 0 (mod ℓ).** -/
theorem eis_test (j : Nat) (g0 : Int) (gs F : List Int) (hlen : F.length ≤ (g0 :: gs).length)
    (h0 : IrrEx.redI j (coef intR F 0) = 0 → False) :
    LayerM.inM j (g0 :: gs) [0] (qred intR intZT (g0 :: gs) (mk intR intZT F)) = false := by
  have hX : (qred intR intZT (g0 :: gs) (mk intR intZT F)).1.1 = (mk intR intZT F).1 :=
    congrArg Subtype.val (red_short intR intZT (g0 :: gs) (mk intR intZT F)
      (Nat.le_trans (PolQuot.len_trim _ _) hlen))
  obtain ⟨r0, hr, hc⟩ := rem_x (qred intR intZT (g0 :: gs) (mk intR intZT F)).1.1
  show LayerM.allT j (MonicDiv.divM intR [0] (qred intR intZT (g0 :: gs) (mk intR intZT F)).1.1).2 = false
  rw [hr]
  apply allT_one j r0
  intro h
  apply h0
  rw [← hc, hX, ext_mk intR intZT F 0] at h
  exact h

/-- **an Eisenstein layer ℤ[y]/(G) is integrally closed at ℓ.** -/
theorem eis_int_closed (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (g0 : Int) (gs F : List Int) (e' : Nat) (hlen : F.length ≤ (g0 :: gs).length)
    (hG : Gm intR intZT (g0 :: gs) = (polRing intR intZT).add
      (pw (polRing intR intZT) (mk intR intZT ([0] ++ [intR.one])) (e' + 1))
      ((polRing intR intZT).mul (mk intR intZT [Int.ofNat (j + 1 + 1)]) (mk intR intZT F)))
    (h0 : IrrEx.redI j (coef intR F 0) = 0 → False)
    (z c c0 : QT intR intZT (g0 :: gs)) (cs : List (QT intR intZT (g0 :: gs)))
    (hint : HomVal.hq (qRing intR intZT (g0 :: gs)) z ((iota intR intZT (g0 :: gs)).f (Int.ofNat (j + 1 + 1))) 0
        (c0 :: cs) (qRing intR intZT (g0 :: gs)).one
      = (qRing intR intZT (g0 :: gs)).mul
        (pw (qRing intR intZT (g0 :: gs)) ((iota intR intZT (g0 :: gs)).f (Int.ofNat (j + 1 + 1))) (cs.length + 1)) c) :
    Exists fun a : QT intR intZT (g0 :: gs) =>
      z = (qRing intR intZT (g0 :: gs)).mul ((iota intR intZT (g0 :: gs)).f (Int.ofNat (j + 1 + 1))) a :=
  LayerIC.layer_int_closed j hpr g0 gs [0] F e'
    (lin_irr (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (GaussDesc.red_pnz j) ((IntRed.rho (j + 1)).f 0))
    hG (eis_test j g0 gs F hlen h0) z c c0 cs hint

end EisIC

#print axioms EisIC.lin_irr
#print axioms EisIC.mul_x0
#print axioms EisIC.rem_x
#print axioms EisIC.allT_one
#print axioms EisIC.eis_test
#print axioms EisIC.eis_int_closed
