/-
  lang/DedTest — Dedekind's criterion as a computable test on integer lists (LGL P2d-0, T4, Tr23f-3g, K7c, MG8-e5:
  the hypotheses of lang/LayerIC from one Boolean computation). For ℓ = j + 2, G = (g0 :: gs) ++ [1],
  φ = p ++ [1], an exponent e′ and a candidate list F,
      dedT j g0 gs p e′ F = true   iff   φ^(e′+1) + ℓ F = G as lists   and   inM_φ(F mod G) = false
  and then G = φ^(e′+1) + ℓ F in ℤ[y] (ded_G) and the remainder test fails for F (ded_F), so with φ̄ irreducible the
  layer ℤ[y]/(G) is integrally closed at ℓ (ded_int_closed, lang/LayerIC.layer_int_closed).
    eqL, eqL_sound, powL, mk_powL, dedT, and_not, ded_G, ded_F, ded_int_closed
  Lean 4 core plus lang/LayerIC; proofs by hand, no axioms.
-/
import lang.LayerIC

namespace DedTest

open DetChain LibRing
open LibInt (intR)
open Found.Mot58 (addR scal mulR)
open Found.Mot60 (ZTest PolT mk polRing mk_val mk_eq)
open HenselDeg (mk_add mk_mul mk_scal)
open PolQuotZ (QT qRing qred Gm)
open AdjRootZ (iota)
open LocDich (intZT)

/-- equality of integer lists as a Boolean. -/
def eqL : List Int → List Int → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: as, b :: bs => decide (a = b) && eqL as bs

theorem eqL_sound : ∀ a b : List Int, eqL a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | a :: as, b :: bs, h => by
    have h1 : a = b := of_decide_eq_true (LayerM.and_l _ _ h)
    have h2 : as = bs := eqL_sound as bs (LayerM.and_r _ _ h)
    rw [h1, h2]

/-- φ^n as a list. -/
def powL (φ : List Int) : Nat → List Int
  | 0 => [1]
  | n + 1 => mulR intR (powL φ n) φ

theorem mk_powL (φ : List Int) : ∀ n, mk intR intZT (powL φ n) = pw (polRing intR intZT) (mk intR intZT φ) n
  | 0 => rfl
  | n + 1 => by
    show mk intR intZT (mulR intR (powL φ n) φ) = (polRing intR intZT).mul (pw (polRing intR intZT) (mk intR intZT φ) n)
      (mk intR intZT φ)
    rw [mk_mul, mk_powL φ n]

/-- **Dedekind's test**: G = φ^(e′+1) + ℓ F and φ̄ ∤ F̄ (the remainder test of lang/LayerM fails for F). -/
def dedT (j : Nat) (g0 : Int) (gs p : List Int) (e' : Nat) (F : List Int) : Bool :=
  eqL (addR intR (powL (p ++ [1]) (e' + 1)) (scal intR (Int.ofNat (j + 1 + 1)) F)) ((g0 :: gs) ++ [1])
    && !(LayerM.inM j (g0 :: gs) p (qred intR intZT (g0 :: gs) (mk intR intZT F)))

theorem and_not : ∀ a b : Bool, (a && !b) = true → a = true ∧ b = false
  | true, false, _ => ⟨rfl, rfl⟩
  | true, true, h => Bool.noConfusion h
  | false, _, h => Bool.noConfusion h

theorem ded_G (j : Nat) (g0 : Int) (gs p : List Int) (e' : Nat) (F : List Int) (h : dedT j g0 gs p e' F = true) :
    Gm intR intZT (g0 :: gs) = (polRing intR intZT).add
      (pw (polRing intR intZT) (mk intR intZT (p ++ [intR.one])) (e' + 1))
      ((polRing intR intZT).mul (mk intR intZT [Int.ofNat (j + 1 + 1)]) (mk intR intZT F)) := by
  have e := eqL_sound _ _ (and_not _ _ h).1
  show mk intR intZT ((g0 :: gs) ++ [intR.one]) = _
  rw [← mk_powL, ← mk_scal, ← mk_add]
  exact congrArg (mk intR intZT) e.symm

theorem ded_F (j : Nat) (g0 : Int) (gs p : List Int) (e' : Nat) (F : List Int) (h : dedT j g0 gs p e' F = true) :
    LayerM.inM j (g0 :: gs) p (qred intR intZT (g0 :: gs) (mk intR intZT F)) = false :=
  (and_not _ _ h).2

/-- **a layer passing Dedekind's test is integrally closed at ℓ.** -/
theorem ded_int_closed (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (g0 : Int) (gs p F : List Int) (e' : Nat)
    (hI : ResField.Irr (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (p.map (IntRed.rho (j + 1)).f))
    (hD : dedT j g0 gs p e' F = true)
    (z c c0 : QT intR intZT (g0 :: gs)) (cs : List (QT intR intZT (g0 :: gs)))
    (hint : HomVal.hq (qRing intR intZT (g0 :: gs)) z ((iota intR intZT (g0 :: gs)).f (Int.ofNat (j + 1 + 1))) 0
        (c0 :: cs) (qRing intR intZT (g0 :: gs)).one
      = (qRing intR intZT (g0 :: gs)).mul
        (pw (qRing intR intZT (g0 :: gs)) ((iota intR intZT (g0 :: gs)).f (Int.ofNat (j + 1 + 1))) (cs.length + 1)) c) :
    Exists fun a : QT intR intZT (g0 :: gs) =>
      z = (qRing intR intZT (g0 :: gs)).mul ((iota intR intZT (g0 :: gs)).f (Int.ofNat (j + 1 + 1))) a :=
  LayerIC.layer_int_closed j hpr g0 gs p F e' hI (ded_G j g0 gs p e' F hD) (ded_F j g0 gs p e' F hD) z c c0 cs hint

end DedTest

#print axioms DedTest.eqL
#print axioms DedTest.eqL_sound
#print axioms DedTest.powL
#print axioms DedTest.mk_powL
#print axioms DedTest.dedT
#print axioms DedTest.and_not
#print axioms DedTest.ded_G
#print axioms DedTest.ded_F
#print axioms DedTest.ded_int_closed
