/-
  lib/acc/AccSatCostB19.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), window 5 request M4 (2026-12-20 09:06),
  nineteenth piece of the counted build (AccSatCostB): the AND list LF of AccSymClosedMD for given seed tables Fs,
  counted: the product of the seed tables (prodC, AccSatCostB1) followed by the counted symS (AccSatCostB18).
    lfC, lfC_val, lfC_le      generic: for any layer data and seed tables Vs
    LFC, LFC_val, LFC_le      the instance of LF: value equals LF n R ps fac f kd B Lm Fs, cost ≤ product cost + symS cost
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSatCostB18

namespace LibAccSatCostB19
open LibAccGateI LibAccSatCostB1 LibAccSatCostB11 LibAccSatCostB12 LibAccSatCostB16 LibAccSatCostB18
  LibAccLayerC LibAccDepthBd LibAccTopMajC LibAccFold2 LibAccSumSym LibAccProdBad LibAccMixedField
  LibAccTimedSlots LibAccToLC LibAccToLCGL LibAccMajFinal LibAccSymClosedMD Found.Pnp815 LibAccPrimeList

/-- **counted LF, generic form.** -/
def lfC (gs : List LG) (k n t : Nat) (Gl : GL) (Bd : List (Nat × Nat)) (w : Nat) (Vs : List (List (List (List Nat)))) :
    List (List Nat) × Nat :=
  ((symSC gs k n t Gl Bd w (prodC Vs).1).1, (prodC Vs).2 + (symSC gs k n t Gl Bd w (prodC Vs).1).2)

theorem lfC_val (gs : List LG) (k n t : Nat) (Gl : GL) (Bd : List (Nat × Nat)) (w : Nat) (Vs : List (List (List (List Nat)))) :
    (lfC gs k n t Gl Bd w Vs).1 = symS gs k n t Gl Bd w (prodL' Vs) := by
  show (symSC gs k n t Gl Bd w (prodC Vs).1).1 = _
  rw [symSC_val, prod_val]

theorem lfC_le (a W : Nat) (ha : 1 ≤ a) (gs : List LG) (k n t : Nat) (Gl : GL) (Bd : List (Nat × Nat)) (w : Nat)
    (Vs : List (List (List (List Nat)))) (hV : AllPos Vs)
    (hg : AllS (fun σ => GOK a W (layT ((gs, k, n, t) :: Gl) σ)) (prodL' Vs))
    (hb : AllS (fun σ => BdOK (layT ((gs, k, n, t) :: Gl) σ) Bd) (prodL' Vs)) :
    (lfC gs k n t Gl Bd w Vs).2 ≤ 2 * (Vs.length + 1) * prodN Vs +
      (LibAccTopOne.lenS (prodL' Vs) * FC a W (shL ((gs, k, n, t) :: Gl) Bd 1 (LibAccTopOne.lenS (prodL' Vs))) 1 1 +
      LibAccTopOne.lenS (prodL' Vs) * FT a W (shL ((gs, k, n, t) :: Gl) Bd 1 (LibAccTopOne.lenS (prodL' Vs))) 1 1 +
      (3 * (topQ Gl Bd k (prodL' Vs) - 1) + 5) *
        (LibAccTopOne.lenS (prodL' Vs) * (DNfun2 (layT ((gs, k, n, t) :: Gl) []) Bd 1 (LibAccTopOne.lenS (prodL' Vs))).2)) := by
  show (prodC Vs).2 + (symSC gs k n t Gl Bd w (prodC Vs).1).2 ≤ _
  rw [prod_val]
  have h2 := symSC_le a W ha gs k n t Gl Bd w (prodL' Vs) hg hb
  exact Nat.add_le_add (prod_le Vs hV) h2

/-- **counted LF.** -/
def LFC (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (kd B Lm : Nat)
    (Fs : Nat → List (List (List Nat))) : List (List Nat) × Nat :=
  lfC (layerOf (toSlots n R ps fac f) (Lm + 1)) (kAt R ps kd (Lm + 1)) B (tF n R ps fac f Lm)
    (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) Lm)
    (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))) (compF R ps fac f n).2.1
    (vecsOf Fs (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1)))

theorem LFC_val (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (kd B Lm : Nat)
    (Fs : Nat → List (List (List Nat))) : (LFC n R ps fac f kd B Lm Fs).1 = LF n R ps fac f kd B Lm Fs :=
  lfC_val _ _ _ _ _ _ _ _

end LibAccSatCostB19

#print axioms LibAccSatCostB19.lfC_val
#print axioms LibAccSatCostB19.lfC_le
#print axioms LibAccSatCostB19.LFC_val
