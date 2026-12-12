/-
  lang/Sw4Point — T51 / G4 (b1) at all n, (sw4 s1) pointwise count: **for n = N + 1 with 11 ∤ n, k ∈ {1, 2} (k = 2 only
  for odd n) and w ∈ O²,
    Σ_{g ∈ box11 n} Σ_{x ∈ dp n} Σ_{a, b ∈ rg x₂} Σ_{v ∈ box4 (Bv N)} term(w; g, x, a, b, v) = [N w₁ + N w₂ = k n]**:
  a nonzero term forces N w₁ + N w₂ = k n (lang/PhiVal, PointUniq.hi_val); if N w₁ + N w₂ = k n there is exactly one
  nonzero term (existence lang/PointExist, uniqueness lang/PointUniq via tuple_eq), which is found layer by layer
  (lang/UniqSum.uniq_layer; occurrences: HeckeMult.count_box, ConvMult.count_dp, RgCount.count_rg, BijCount.count_box4).
  Lean 4 core only, proofs by hand (lib_int, lib_ring), no axioms.
-/
import lang.Sw4Bound
import lang.PhiVal
import lang.RgCount
import lang.ListCount
import lang.ConvMult
import lang.HeckeMult11
import lib.RingTac
import lib.IntRing

namespace Sw4Point

open FTAChain DetChain YMChain FiniteRecChain BijCount RangeSplit Sw4Defs
open Euc11 (en nrm)
open HermRed (ml cj)

local notation "Z" => LibInt.intR

/-- the nested sum for a fixed w. -/
def F (N : Nat) (k : Int) (w : P4) : Int :=
  sumK Z (fun (g : Int × Int) => sumK Z (fun (x : Nat × Nat) => sumK Z (fun (a : Nat) => sumK Z (fun (b : Nat) =>
    sumK Z (fun (v : P4) => term (N + 1) k w g x a b v) (box4 (Sw4Bound.Bv N))) (rg x.2)) (rg x.2)) (ConvMult.dp (N + 1)))
    (HeckeMult11.box11 (N + 1))

/-- the hypothesis on k. -/
def KOk (N kk : Nat) : Prop := kk = 1 ∨ (kk = 2 ∧ ∃ j : Int, Int.ofNat (N + 1) = 2 * j + 1)

theorem k12 (N kk : Nat) (hk : KOk N kk) : kk = 1 ∨ kk = 2 := by
  cases hk with
  | inl h => exact Or.inl h
  | inr h => exact Or.inr h.1

/-- a factor of an odd number is odd. -/
theorem hk_of (N kk d M : Nat) (hk : KOk N kk) (h : d * (M + 1) = N + 1) :
    Int.ofNat kk = 1 ∨ (Int.ofNat kk = 2 ∧ ∃ i : Int, Int.ofNat (M + 1) = 2 * i + 1) := by
  cases hk with
  | inl h1 => rw [h1]; exact Or.inl rfl
  | inr h2 =>
    obtain ⟨e2, j, hj⟩ := h2
    rw [e2]
    refine Or.inr ⟨rfl, ?_⟩
    rcases GaussInt.int_even_odd (Int.ofNat (M + 1)) with ⟨i, hi⟩ | hi
    · refine (EvenNorm.odd_ne j (Int.ofNat d * i) ?_).elim
      rw [← hj, ← congrArg Int.ofNat h]
      show Int.ofNat d * Int.ofNat (M + 1) = _
      rw [hi]
      generalize Int.ofNat d = D
      lib_int
    · exact hi

/-- **a nonzero term forces N w₁ + N w₂ = k n.** -/
theorem cond_val (N : Nat) (k : Int) (w : P4) (g : Int × Int) (x : Nat × Nat) (a b : Nat) (v : P4)
    (h : Cond (N + 1) k w g x a b v) : en w.1 + en w.2 = k * Int.ofNat (N + 1) := by
  obtain ⟨c1, c2, ⟨M, hM, _, _, t, ht⟩, c4, c5⟩ := h
  rw [hM] at c1 c4 c5
  have hq := PointUniq.hi_val (PointUniq.cOf a b) v.1 v.2 M t k ht c4
  have pv := PhiVal.phi_val g (PointUniq.cOf a b) v.1 v.2 (Int.ofNat (M + 1)) t ht
  rw [hq, c2.1] at pv
  rw [c5]
  show en (ml v.1 g) + en (PointUniq.W2 g (PointUniq.cOf a b) v.1 v.2 (Int.ofNat (M + 1))) = _
  refine pv.trans ?_
  rw [← c1]
  show Int.ofNat (M + 1) * Int.ofNat x.1 * k = k * (Int.ofNat x.1 * Int.ofNat (M + 1))
  generalize Int.ofNat (M + 1) = m
  generalize Int.ofNat x.1 = d
  lib_int

/-- **two nonzero terms for the same w have the same index.** -/
theorem tuple_eq (N kk : Nat) (hk : KOk N kk) (w : P4) (g : Int × Int) (x : Nat × Nat) (a b : Nat) (v : P4)
    (g0 : Int × Int) (x0 : Nat × Nat) (a0 b0 : Nat) (v0 : P4)
    (h : Cond (N + 1) (Int.ofNat kk) w g x a b v) (h0 : Cond (N + 1) (Int.ofNat kk) w g0 x0 a0 b0 v0) :
    g = g0 ∧ x = x0 ∧ a = a0 ∧ b = b0 ∧ v = v0 := by
  obtain ⟨c1, c2, ⟨M, hM, ha, hb, ht⟩, c4, c5⟩ := h
  obtain ⟨d1, d2, ⟨M0, hM0, ha0, hb0, ht0⟩, d4, d5⟩ := h0
  have c1' := c1
  have d1' := d1
  rw [hM] at c1' c4 c5
  rw [hM0] at d1' d4 d5
  have hg0 : en g0 ≠ 0 := by
    rw [d2.1]
    intro e
    obtain ⟨D, hD⟩ := Sw4Bound.nz_left x0.1 M0 N d1'
    rw [hD] at e
    exact Nat.noConfusion (Int.ofNat.inj e)
  have hnorm : en g0 * Int.ofNat (M0 + 1) = en g * Int.ofNat (M + 1) := by
    rw [d2.1, c2.1]
    exact congrArg Int.ofNat (d1'.trans c1'.symm)
  have e1 : ml v0.1 g0 = ml v.1 g := congrArg Prod.fst (d5.symm.trans c5)
  have e2 := congrArg Prod.snd (d5.symm.trans c5)
  obtain ⟨ug, uM, ua, ub, ux, uy⟩ := PointUniq.uniq g0 g v0.1 v0.2 v.1 v.2 M0 M a0 b0 a b (Int.ofNat kk)
    (hk_of N kk x0.1 M0 hk d1') (hk_of N kk x.1 M hk c1') d2.2 c2.2 hg0 hnorm ha0 hb0 ha hb ht0 ht d4 c4 e1 e2
  have hx1 : x.1 = x0.1 := Int.ofNat.inj (c2.1.symm.trans (by rw [ug]; exact d2.1))
  have hx2 : x.2 = x0.2 := hM.trans ((congrArg (fun z => z + 1) uM).trans hM0.symm)
  exact ⟨ug, Prod.ext hx1 hx2, ua, ub, Prod.ext ux uy⟩

theorem term_zero (N kk : Nat) (hk : KOk N kk) (w : P4) (g : Int × Int) (x : Nat × Nat) (a b : Nat) (v : P4)
    (g0 : Int × Int) (x0 : Nat × Nat) (a0 b0 : Nat) (v0 : P4) (h0 : Cond (N + 1) (Int.ofNat kk) w g0 x0 a0 b0 v0)
    (hne : ¬ (g = g0 ∧ x = x0 ∧ a = a0 ∧ b = b0 ∧ v = v0)) : term (N + 1) (Int.ofNat kk) w g x a b v = (Z).zero := by
  by_cases hz : term (N + 1) (Int.ofNat kk) w g x a b v = (Z).zero
  · exact hz
  · exact absurd (tuple_eq N kk hk w g x a b v g0 x0 a0 b0 v0 (term_ne _ _ _ _ _ _ _ _ hz) h0) hne

/-- **[N w₁ + N w₂ = k n] = F.** -/
theorem point (N kk : Nat) (hk : KOk N kk) (h11 : ∀ j : Int, Int.ofNat (N + 1) ≠ 11 * j) (w : P4) :
    F N (Int.ofNat kk) w = ListCount.ind (fun w : P4 => en w.1 + en w.2) (Int.ofNat kk * Int.ofNat (N + 1)) w := by
  unfold ListCount.ind
  by_cases hw : en w.1 + en w.2 = Int.ofNat kk * Int.ofNat (N + 1)
  · rw [ite_pos' _ _ hw]
    have hkk : Int.ofNat kk = 1 ∨ (Int.ofNat kk = 2 ∧ ∃ j : Int, Int.ofNat (N + 1) = 2 * j + 1) := by
      cases hk with
      | inl h1 => rw [h1]; exact Or.inl rfl
      | inr h2 => rw [h2.1]; exact Or.inr ⟨rfl, h2.2⟩
    obtain ⟨g0, x0, y0, M0, a0, b0, pg, hn, ha, hb, ht, hv, e1, e2⟩ := PointExist.exist w.1 w.2 N _ hkk h11 hw
    let X0 : Nat × Nat := (nrm g0, M0 + 1)
    let V0 : P4 := (x0, y0)
    have hC : Cond (N + 1) (Int.ofNat kk) w g0 X0 a0 b0 V0 := by
      refine ⟨?_, ⟨(Euc11.nrm_cast g0).symm, pg⟩, ⟨M0, rfl, ha, hb, ht⟩, hv, Prod.ext e1 e2⟩
      apply Int.ofNat.inj
      show Int.ofNat (nrm g0) * Int.ofNat (M0 + 1) = Int.ofNat (N + 1)
      rw [Euc11.nrm_cast]
      exact hn
    have hgx := Sw4Bound.gx_box N _ w g0 X0 a0 b0 V0 hC
    have hvb := Sw4Bound.v_box N kk (k12 N kk hk) w g0 X0 a0 b0 V0 hC
    unfold F
    apply UniqSum.uniq_layer _ g0 _ _ _ (HeckeMult.count_box Z g0 (12 * (N + 1)) hgx.1.1 hgx.1.2)
    · apply UniqSum.uniq_layer _ X0 _ _ _ (ConvMult.count_dp X0 (N + 1) hgx.2.1 hgx.2.2)
      · apply UniqSum.uniq_layer _ a0 _ _ _ (RgCount.count_rg a0 (M0 + 1) ha)
        · apply UniqSum.uniq_layer _ b0 _ _ _ (RgCount.count_rg b0 (M0 + 1) hb)
          · apply UniqSum.uniq_layer _ V0 _ _ _ (count_box4 V0 _ hvb)
            · exact term_one _ _ _ _ _ _ _ _ hC
            · intro v hv0
              exact term_zero N kk hk w g0 X0 a0 b0 v g0 X0 a0 b0 V0 hC (fun e => hv0 e.2.2.2.2)
          · intro b hb0
            exact UniqSum.zero_sum _ (fun (v : P4) => term_zero N kk hk w g0 X0 a0 b v g0 X0 a0 b0 V0 hC
              (fun e => hb0 e.2.2.2.1)) _
        · intro a ha0
          exact UniqSum.zero_sum _ (fun (b : Nat) => UniqSum.zero_sum _ (fun (v : P4) =>
            term_zero N kk hk w g0 X0 a b v g0 X0 a0 b0 V0 hC (fun e => ha0 e.2.2.1)) _) _
      · intro x hx0
        exact UniqSum.zero_sum _ (fun (a : Nat) => UniqSum.zero_sum _ (fun (b : Nat) => UniqSum.zero_sum _ (fun (v : P4) =>
          term_zero N kk hk w g0 x a b v g0 X0 a0 b0 V0 hC (fun e => hx0 e.2.1)) _) _) _
    · intro g hg0
      exact UniqSum.zero_sum _ (fun (x : Nat × Nat) => UniqSum.zero_sum _ (fun (a : Nat) => UniqSum.zero_sum _ (fun (b : Nat) =>
        UniqSum.zero_sum _ (fun (v : P4) => term_zero N kk hk w g x a b v g0 X0 a0 b0 V0 hC (fun e => hg0 e.1)) _) _) _) _
  · rw [ite_neg' _ _ hw]
    unfold F
    exact UniqSum.zero_sum _ (fun (g : Int × Int) => UniqSum.zero_sum _ (fun (x : Nat × Nat) => UniqSum.zero_sum _ (fun (a : Nat) =>
      UniqSum.zero_sum _ (fun (b : Nat) => UniqSum.zero_sum _ (fun (v : P4) => by
        by_cases hz : term (N + 1) (Int.ofNat kk) w g x a b v = (Z).zero
        · exact hz
        · exact absurd (cond_val N _ w g x a b v (term_ne _ _ _ _ _ _ _ _ hz)) hw) _) _) _) _) _

end Sw4Point

#print axioms Sw4Point.F
#print axioms Sw4Point.KOk
#print axioms Sw4Point.k12
#print axioms Sw4Point.hk_of
#print axioms Sw4Point.cond_val
#print axioms Sw4Point.tuple_eq
#print axioms Sw4Point.term_zero
#print axioms Sw4Point.point
