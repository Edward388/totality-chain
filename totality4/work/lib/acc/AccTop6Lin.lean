/-
  lib/acc/AccTop6Lin.lean — T46 shared library, P vs NP cell 5' (round 686). **Large gates cost linearly, not 6^B.**
  Circuit Cs ++ Cb under a MOD_6 top table computing bit 1 of the count, with a free mask m (other inputs 0) seen at
  most once by every small gate (Cs); large gates (Cb) unrestricted. On the free inputs z every gate sum is a linear
  form (fm_wz), the small gates together give one more form (via AccTop6G.tsum_eq), and the output is a function of
  these |Cb| + 1 forms mod 6; AccB2Forms6.b2_forms6_lin then gives cnt m < 28 (|Cb| + 2) (lin_mask).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTop6Big
import lib.acc.AccB2Forms6
namespace LibAccTop6Lin
set_option autoImplicit false
open LibAccB2Forms (bit1)
open LibAccEisRun (cnt lf)
open LibAccTop6L (wz)
open LibAccTop6G (getB addAt wz_add rep0 rep0_len wz_rep0 addAt_len tsum asum dl dl_len tsum_eq)
open LibAccTop6C (ce fm topsum Gate fill fill_len cnt_fill getB_fill_f getB_fill_t rank restrict)
open LibAccTop6Big (topsum_app)
open LibMod (md)

def mkD (l : Nat → Nat) : Nat → List Nat
  | 0 => []
  | t + 1 => l t :: mkD l t

theorem lf_wz (l : Nat → Nat) : ∀ z : List Bool, lf l z = wz (mkD l z.length) z
  | [] => rfl
  | b :: w => by
    show cond b (l w.length) 0 + lf l w = cond b (l w.length) 0 + wz (mkD l w.length) w
    rw [lf_wz l w]

def lfun : List Nat → Nat → Nat
  | [], _ => 0
  | d :: D, j => cond (Nat.beq j D.length) d (lfun D j)

theorem mkD_congr (l l' : Nat → Nat) : ∀ k, (∀ j, j < k → l j = l' j) → mkD l k = mkD l' k
  | 0, _ => rfl
  | k + 1, h => by
    show l k :: mkD l k = l' k :: mkD l' k
    rw [h k (Nat.lt_succ_self k), mkD_congr l l' k (fun j hj => h j (Nat.lt_succ_of_lt hj))]

theorem beq_ne (a b : Nat) (h : a < b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact absurd (LibMod.beq_true hb) (Nat.ne_of_lt h)

theorem mkD_lfun : ∀ D : List Nat, mkD (lfun D) D.length = D
  | [] => rfl
  | d :: D => by
    show lfun (d :: D) D.length :: mkD (lfun (d :: D)) D.length = d :: D
    have e1 : lfun (d :: D) D.length = d := by
      show cond (Nat.beq D.length D.length) d (lfun D D.length) = d
      rw [LibMod.beq_self]; rfl
    rw [e1, mkD_congr (lfun (d :: D)) (lfun D) D.length (fun j hj => by
      show cond (Nat.beq j D.length) d (lfun D j) = lfun D j
      rw [beq_ne j D.length hj]; rfl), mkD_lfun D]

/-- A list form of length t read as an lf-form. -/
theorem wz_lf (D : List Nat) (z : List Bool) (hz : z.length = D.length) : wz D z = lf (lfun D) z := by
  rw [lf_wz, hz, mkD_lfun]

/-- **Every gate sum on the free inputs is a list form.** -/
theorem fm_wz (m : List Bool) : ∀ S : List (Nat × Nat), ∃ D : List Nat, D.length = cnt m ∧
    ∀ z : List Bool, z.length = cnt m → fm (fill m z) S = wz D z
  | [] => ⟨rep0 (cnt m), rep0_len _, fun z _ => (wz_rep0 _ z).symm⟩
  | e :: S => by
    obtain ⟨D, hD, hf⟩ := fm_wz m S
    cases hm : getB m e.1 with
    | false =>
      refine ⟨D, hD, fun z hz => ?_⟩
      show cond (getB (fill m z) e.1) e.2 0 + fm (fill m z) S = wz D z
      rw [getB_fill_f m z e.1 hm, hf z hz]; exact Nat.zero_add _
    | true =>
      refine ⟨addAt D (rank m e.1) e.2, by rw [addAt_len, hD], fun z hz => ?_⟩
      show cond (getB (fill m z) e.1) e.2 0 + fm (fill m z) S = wz (addAt D (rank m e.1) e.2) z
      rw [getB_fill_t m z e.1 hm hz, hf z hz, wz_add D z _ _ (by rw [hz, hD]), Nat.add_comm]

/-- **The large gates' total depends only on their forms mod 6.** -/
theorem big_forms (m : List Bool) : ∀ Cb : List Gate, ∃ A : Nat → Nat → Nat,
    ∀ z z' : List Bool, z.length = cnt m → z'.length = cnt m →
      (∀ i, i < Cb.length → md 6 (lf (A i) z) = md 6 (lf (A i) z')) → topsum (fill m z) Cb = topsum (fill m z') Cb
  | [] => ⟨fun _ _ => 0, fun _ _ _ _ _ => rfl⟩
  | g :: Cb => by
    obtain ⟨A', hA'⟩ := big_forms m Cb
    obtain ⟨D, hD, hf⟩ := fm_wz m g.1
    refine ⟨fun i => match i with | 0 => lfun D | i + 1 => A' i, fun z z' hz hz' h => ?_⟩
    show g.2 (md 6 (fm (fill m z) g.1)) + topsum (fill m z) Cb = g.2 (md 6 (fm (fill m z') g.1)) + topsum (fill m z') Cb
    have h0 : md 6 (lf (lfun D) z) = md 6 (lf (lfun D) z') := h 0 (Nat.succ_pos _)
    rw [hf z hz, hf z' hz', wz_lf D z (by rw [hz, hD]), wz_lf D z' (by rw [hz', hD]), h0,
      hA' z z' hz hz' (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))]

/-- **A free mask seen at most once by every small gate has fewer than 28 (|Cb| + 2) free positions, whatever the
    large gates are.** -/
theorem lin_mask (Cs Cb : List Gate) (h : Nat → Bool) (m : List Bool)
    (hC : ∀ x : List Bool, x.length = m.length → h (md 6 (topsum x (Cs ++ Cb))) = bit1 (cnt x))
    (hce : ∀ g, g ∈ Cs → ce m g.1 ≤ 1) : cnt m < 28 * (Cb.length + 1 + 1) := by
  have h6 : (0 : Nat) < 6 := Nat.succ_pos 5
  obtain ⟨G, hG⟩ := restrict m (cnt m) rfl Cs hce
  obtain ⟨A, hA⟩ := big_forms m Cb
  apply LibAccB2Forms6.b2_forms6_lin (cnt m) (Cb.length + 1)
    (fun i => match i with | 0 => lfun (dl (cnt m) G) | i + 1 => A i)
  intro x y hx hy hf
  have val : ∀ z : List Bool, z.length = cnt m →
      bit1 (cnt z) = h (md 6 (md 6 (asum G + wz (dl (cnt m) G) z) + topsum (fill m z) Cb)) := by
    intro z hz
    rw [← tsum_eq (cnt m) z hz G, LibMod.md_add_l h6, ← hG z hz, ← topsum_app, ← cnt_fill m z hz]
    exact (hC (fill m z) (fill_len m z)).symm
  have hl : (dl (cnt m) G).length = cnt m := dl_len _ _
  have h0 : md 6 (wz (dl (cnt m) G) x) = md 6 (wz (dl (cnt m) G) y) := by
    rw [wz_lf _ x (by rw [hx, hl]), wz_lf _ y (by rw [hy, hl])]
    exact hf 0 (Nat.succ_pos _)
  have hs : md 6 (asum G + wz (dl (cnt m) G) x) = md 6 (asum G + wz (dl (cnt m) G) y) := by
    rw [← LibMod.md_add_r h6, h0, LibMod.md_add_r h6]
  rw [val x hx, val y hy, hs, hA x y hx hy (fun i hi => hf (i + 1) (Nat.succ_lt_succ hi))]

end LibAccTop6Lin

#print axioms LibAccTop6Lin.mkD
#print axioms LibAccTop6Lin.lf_wz
#print axioms LibAccTop6Lin.lfun
#print axioms LibAccTop6Lin.mkD_congr
#print axioms LibAccTop6Lin.beq_ne
#print axioms LibAccTop6Lin.mkD_lfun
#print axioms LibAccTop6Lin.wz_lf
#print axioms LibAccTop6Lin.fm_wz
#print axioms LibAccTop6Lin.big_forms
#print axioms LibAccTop6Lin.lin_mask
