/-
  lang/DedCoef — Dedekind's layer condition is stable under a coefficientwise change modulo ℓ² (LGL P2d-0, T4, K7c,
  MG9d-3c-3h, Serre generator step). lang/DedApprox states the stability for G′ = G + ℓ² D in polRing; here the
  hypotheses are the coefficient congruences a global approximation θ of a local generator β delivers: if
      g′_i = g_i + ℓ (ℓ D_i)   for every i,   len g′ = len g,   len D ≤ len g,
  then G′ = g′ ++ [1] equals G + ℓ (ℓ D) in polRing (gm_shift; the leading 1 is untouched because D is short), and the
  layer hypotheses ConjBothU.LayH of G with a short F pass to G′ with F′ = F + ℓ D (ded_coef).
    coef_short, coef_app_lt, coef_app_tail, len_addR_le, gm_shift, ded_coef
  Lean 4 core plus lang/DedApprox; proofs by hand (lib_int), no axioms.
-/
import lang.DedApprox

namespace DedCoef

open DetChain LibRing
open LibInt (intR)
open Found.Mot57 (coef Ext)
open Found.Mot58 (addR scal coef_add coef_scal)
open Found.Mot60 (polRing mk mk_eq)
open HenselDeg (mk_add mk_scal)
open PolQuotZ (Gm)
open LocDich (intZT)

/-- coefficients past the length vanish. -/
theorem coef_short : ∀ (l : List Int) (i : Nat), l.length ≤ i → coef intR l i = 0
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: l, i + 1, h => coef_short l i (Nat.le_of_succ_le_succ h)

theorem coef_app_lt (c : Int) : ∀ (b : List Int) (i : Nat), i < b.length → coef intR (b ++ [c]) i = coef intR b i
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: b, i + 1, h => coef_app_lt c b i (Nat.lt_of_succ_lt_succ h)

/-- past the old coefficients, b ++ [c] only depends on the length of b. -/
theorem coef_app_tail (c : Int) : ∀ (b b' : List Int) (i : Nat), b.length = b'.length → b.length ≤ i →
    coef intR (b ++ [c]) i = coef intR (b' ++ [c]) i
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _ => Nat.noConfusion h
  | _ :: _, [], _, h, _ => Nat.noConfusion h
  | _ :: _, _ :: _, 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: b, _ :: b', i + 1, h, hi => coef_app_tail c b b' i (Nat.succ.inj h) (Nat.le_of_succ_le_succ hi)

theorem len_addR_le (n : Nat) : ∀ a b : List Int, a.length ≤ n → b.length ≤ n → (addR intR a b).length ≤ n
  | [], _, _, hb => hb
  | _ :: _, [], ha, _ => ha
  | _ :: a, _ :: b, ha, hb => by
    cases n with
    | zero => exact absurd ha (Nat.not_succ_le_zero _)
    | succ n => exact Nat.succ_le_succ (len_addR_le n a b (Nat.le_of_succ_le_succ ha) (Nat.le_of_succ_le_succ hb))

theorem add_zero_r (x c : Int) : x = x + c * 0 := by lib_int

/-- **coefficient congruences give the polRing identity G′ = G + c D.** -/
theorem gm_shift (g g' D : List Int) (c : Int) (hl : g'.length = g.length) (hD : D.length ≤ g.length)
    (hc : ∀ i, coef intR g' i = coef intR g i + c * coef intR D i) :
    mk intR intZT (g' ++ [intR.one]) = (polRing intR intZT).add (mk intR intZT (g ++ [intR.one]))
      ((polRing intR intZT).mul (mk intR intZT [c]) (mk intR intZT D)) := by
  rw [← mk_scal, ← mk_add]
  refine mk_eq intR intZT _ _ (fun i => ?_)
  rw [coef_add, coef_scal]
  cases Nat.lt_or_ge i g.length with
  | inl h =>
    rw [coef_app_lt _ g' i (Nat.lt_of_lt_of_le h (Nat.le_of_eq hl.symm)), coef_app_lt _ g i h]
    exact hc i
  | inr h =>
    rw [coef_short D i (Nat.le_trans hD h), coef_app_tail _ g' g i hl (Nat.le_trans (Nat.le_of_eq hl) h)]
    exact add_zero_r _ c

/-- **Dedekind's layer hypotheses survive g′ ≡ g (mod ℓ²) coefficientwise.** -/
theorem ded_coef (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (g0 : Int) (gs p F : List Int)
    (e' : Nat) (hL : ConjBothU.LayH j hpr g0 gs p F e') (hlen : F.length ≤ (g0 :: gs).length)
    (g0' : Int) (gs' D : List Int) (hl : gs'.length = gs.length) (hD : D.length ≤ (g0 :: gs).length)
    (hc : ∀ i, coef intR (g0' :: gs') i
      = coef intR (g0 :: gs) i + Int.ofNat (j + 1 + 1) * (Int.ofNat (j + 1 + 1) * coef intR D i)) :
    ConjBothU.LayH j hpr g0' gs' p (addR intR F (scal intR (Int.ofNat (j + 1 + 1)) D)) e' := by
  have hl' : (g0' :: gs').length = (g0 :: gs).length := congrArg Nat.succ hl
  have hsD : (scal intR (Int.ofNat (j + 1 + 1)) D).length ≤ (g0 :: gs).length :=
    Nat.le_trans (Nat.le_of_eq (DedApprox.len_scal _ D)) hD
  have hG : Gm intR intZT (g0' :: gs') = (polRing intR intZT).add (Gm intR intZT (g0 :: gs))
      ((polRing intR intZT).mul (mk intR intZT [Int.ofNat (j + 1 + 1)])
        ((polRing intR intZT).mul (mk intR intZT [Int.ofNat (j + 1 + 1)]) (mk intR intZT D))) := by
    rw [← mk_scal intR intZT (Int.ofNat (j + 1 + 1)) D]
    exact gm_shift (g0 :: gs) (g0' :: gs') (scal intR (Int.ofNat (j + 1 + 1)) D) (Int.ofNat (j + 1 + 1)) hl' hsD
      (fun i => (hc i).trans (by rw [coef_scal]; rfl))
  exact DedApprox.ded_approx j hpr g0 gs p F e' hL hlen g0' gs' D _ hG
    (by rw [mk_add, mk_scal])
    (Nat.le_trans (len_addR_le _ F _ hlen hsD) (Nat.le_of_eq hl'.symm))

end DedCoef

#print axioms DedCoef.coef_short
#print axioms DedCoef.coef_app_lt
#print axioms DedCoef.coef_app_tail
#print axioms DedCoef.len_addR_le
#print axioms DedCoef.add_zero_r
#print axioms DedCoef.gm_shift
#print axioms DedCoef.ded_coef
