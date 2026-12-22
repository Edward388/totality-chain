/-
  lib/acc/AccFieldCost35.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F35: the gate polynomial
  bounds of AccSatCostB14 with degree bounds instead of the fan-in caps. With n inputs, t seeds and MOD exponent ≤ e:
      nT (gatePolW k g s) ≤ gA' k n t e,  width ≤ gW' k t e = t·k + e·(k·(k+1)^e) + 1             (gatePolW_le')
      nT (gatePol k g s) ≤ gA' k n t e · 2^(gW' k t e)                                          (gatePol_le')
  where gA' replaces the MOD term (1 + (2^n)^k)^e by (1 + ((n+1)^((k+1)^e))^k)^e (AccFieldCost34) and the width no longer
  depends on n (the elementary symmetric polynomial of degree m has width m). So the wire substitution factor 2^width
  is independent of the fan-in.
    wd_esym_deg, wd_fact_deg, wd_prodE_deg, gA', gW', gatePolW_le', gatePol_le'
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost34

namespace LibAccFieldCost35
open LibAccGateI LibAccSubstI LibAccSatCostB7 LibAccSatCostB8 LibAccSatCostB9 LibAccSatCostB10 LibAccSatCostB13
  LibAccAndRS LibAccOrRS LibAccRSCount LibAccGatePolL LibAccWirePol LibAccLayerC
open LibAccSatCostB14 LibAccFieldCost34 LibAccLucasB LibAccLayerNorm LibAccSatCostB9 LibAccSatCostB10

theorem wd_esym_deg : ∀ (ys : List Nat) (m : Nat), WdLe m (esymI ys m)
  | [], 0 => wd_constI 0 1
  | [], _ + 1 => trivial
  | _ :: _, 0 => wd_constI _ 1
  | y :: ys, m + 1 => by
    show WdLe (m + 1) (esymI ys (m + 1) ++ mulI (varI y) (esymI ys m))
    refine wd_app _ _ _ (wd_esym_deg ys (m + 1)) ?_
    rw [Nat.add_comm]
    exact wd_mulI 1 m _ _ (wd_varI 1 y (Nat.le_refl 1)) (wd_esym_deg ys m)

theorem wd_fact_deg (k : Nat) (ys : List Nat) (i : Nat) : WdLe (k * pp (k + 1) i) (factI k ys i) :=
  wd_neg1 _ _ (wd_powI _ _ (wd_esym_deg ys _) k)

theorem wd_prodE_deg (k : Nat) (ys : List Nat) : ∀ e, WdLe (e * (k * pp (k + 1) e)) (prodE k ys e)
  | 0 => by rw [Nat.zero_mul]; exact wd_constI 0 1
  | e + 1 => by
    show WdLe ((e + 1) * (k * pp (k + 1) (e + 1))) (mulI (prodE k ys e) (factI k ys e))
    have hp : k * pp (k + 1) e ≤ k * pp (k + 1) (e + 1) :=
      Nat.mul_le_mul_left k (pp_mono (k + 1) (Nat.le_add_left 1 k) (Nat.le_succ e))
    have h := wd_mulI _ _ _ _ (wd_mono _ _ _ (Nat.mul_le_mul_left e hp) (wd_prodE_deg k ys e))
      (wd_mono _ _ _ hp (wd_fact_deg k ys e))
    refine wd_mono _ _ _ (Nat.le_of_eq ?_) h
    generalize k * pp (k + 1) (e + 1) = x; lib_nat

/-- the term bound with the degree form of the MOD term. -/
def gA' (k n t e : Nat) : Nat :=
  (1 + (2 * n) ^ k) ^ t + (1 + (1 + n ^ k) ^ t) + (1 + (1 + ((n + 1) ^ pp (k + 1) e) ^ k) ^ e) + 1
/-- the width bound, independent of the fan-in. -/
def gW' (k t e : Nat) : Nat := t * k + e * (k * pp (k + 1) e) + 1

theorem gatePolW_le' (k : Nat) (g : LG) (s : List (List Nat)) (e : Nat) (he : ∀ p e', g.1 = GK.modK p e' → e' ≤ e) :
    nT (gatePolW k g s) ≤ gA' k g.2.length s.length e ∧ WdLe (gW' k s.length e) (gatePolW k g s) := by
  obtain ⟨kind, ws⟩ := g
  cases kind with
  | andK =>
    show nT (andRS k (rangeFrom 0 ws.length) s) ≤ _ ∧ WdLe _ (andRS k (rangeFrom 0 ws.length) s)
    refine ⟨?_, wd_mono _ _ _ ?_ (wd_andRS k _ s)⟩
    · rw [nT_andRS, len_range]
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  | orK =>
    show nT (constI 1 ++ scI (-1) (prodR k (rangeFrom 0 ws.length) s)) ≤ _ ∧ WdLe _ (constI 1 ++ scI (-1) (prodR k _ s))
    refine ⟨?_, wd_neg1 _ _ (wd_mono _ _ _ ?_ (wd_prodR k _ s))⟩
    · rw [nT_neg1, nT_prodR, len_range]
      exact Nat.le_trans (Nat.le_add_left _ ((1 + (2 * ws.length) ^ k) ^ s.length))
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  | passK =>
    show nT (match ws.length with | 0 => [] | _ + 1 => varI 0) ≤ _ ∧ WdLe _ (match ws.length with | 0 => [] | _ + 1 => varI 0)
    cases ws.length with
    | zero => exact ⟨Nat.zero_le _, trivial⟩
    | succ _ => exact ⟨Nat.le_add_left 1 _, wd_varI _ 0 (Nat.le_add_left 1 _)⟩
  | modK p e' =>
    have hle : e' ≤ e := he p e' rfl
    show nT (constI 1 ++ scI (-1) (prodE k (rangeFrom 0 ws.length) e')) ≤ _ ∧ WdLe _ (constI 1 ++ scI (-1) (prodE k _ e'))
    have hpp : pp (k + 1) e' ≤ pp (k + 1) e := pp_mono (k + 1) (Nat.le_add_left 1 k) hle
    refine ⟨?_, wd_neg1 _ _ (wd_mono _ _ _ ?_ (wd_prodE_deg k _ e'))⟩
    · rw [nT_neg1]
      have h1 := prodE_deg k (rangeFrom 0 ws.length) e'
      rw [len_range] at h1
      have h2 : (1 + ((ws.length + 1) ^ pp (k + 1) e') ^ k) ^ e' ≤ (1 + ((ws.length + 1) ^ pp (k + 1) e) ^ k) ^ e :=
        Nat.le_trans (pow_base (Nat.add_le_add_left (pow_base (pow_le_exp' (Nat.le_add_left 1 _) hpp) k) 1) e')
          (pow_mono_e (Nat.le_add_right 1 _) hle)
      exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans h1 h2) 1)
        (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
    · exact Nat.le_trans (Nat.mul_le_mul hle (Nat.mul_le_mul_left k hpp))
        (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))

/-- **Size of a gate polynomial, degree form.** -/
theorem gatePol_le' (k : Nat) (g : LG) (s : List (List Nat)) (e : Nat) (he : ∀ p e', g.1 = GK.modK p e' → e' ≤ e) :
    nT (gatePol k g s) ≤ gA' k g.2.length s.length e * 2 ^ gW' k s.length e ∧
      WdLe (gW' k s.length e) (gatePol k g s) := by
  have hw := gatePolW_le' k g s e he
  have h1 := nT_substI (wireQ g.2) 2 _ (by decide) (fun i => (nT_wireQ g.2 i).1) _ hw.2
  have h2 := wd_substI (wireQ g.2) 1 _ (fun i => (nT_wireQ g.2 i).2) _ hw.2
  rw [Nat.mul_one] at h2
  exact ⟨Nat.le_trans h1 (Nat.mul_le_mul_right _ hw.1), h2⟩

end LibAccFieldCost35

#print axioms LibAccFieldCost35.wd_esym_deg
#print axioms LibAccFieldCost35.wd_fact_deg
#print axioms LibAccFieldCost35.wd_prodE_deg
#print axioms LibAccFieldCost35.gatePolW_le'
#print axioms LibAccFieldCost35.gatePol_le'
