/-
  lib/acc/AccTop6LinF.lean — T46 shared library, P vs NP cell 5' (round 688). **Large gates counted by distinct
  forms.** In lin_mask (round 686) the loss is the number of distinct linear forms (mod 6) that the large gates read on
  the free inputs, not the number of large gates: if every large gate's sum on fill m z agrees mod 6 with one of r
  forms F 0, ..., F (r-1), then cnt m < 28 (r + 2) (lin_mask_F). Large gates with the same weighted input set but
  different functions merge for free.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTop6Lin
namespace LibAccTop6LinF
set_option autoImplicit false
open LibAccB2Forms (bit1)
open LibAccEisRun (cnt lf)
open LibAccTop6G (asum dl dl_len tsum_eq)
open LibAccTop6C (ce fm topsum Gate fill fill_len cnt_fill restrict)
open LibAccTop6Big (topsum_app)
open LibAccTop6Lin (lfun wz_lf)
open LibMod (md)

theorem big_F (m : List Bool) (r : Nat) (F : Nat → Nat → Nat) : ∀ Cb : List Gate,
    (∀ g, g ∈ Cb → ∃ i, i < r ∧ ∀ z : List Bool, z.length = cnt m → md 6 (fm (fill m z) g.1) = md 6 (lf (F i) z)) →
    ∀ z z' : List Bool, z.length = cnt m → z'.length = cnt m →
      (∀ i, i < r → md 6 (lf (F i) z) = md 6 (lf (F i) z')) → topsum (fill m z) Cb = topsum (fill m z') Cb
  | [], _, _, _, _, _, _ => rfl
  | g :: Cb, hF, z, z', hz, hz', h => by
    obtain ⟨i, hi, hg⟩ := hF g (List.Mem.head _)
    show g.2 (md 6 (fm (fill m z) g.1)) + topsum (fill m z) Cb = g.2 (md 6 (fm (fill m z') g.1)) + topsum (fill m z') Cb
    rw [hg z hz, hg z' hz', h i hi,
      big_F m r F Cb (fun g' hg' => hF g' (List.Mem.tail _ hg')) z z' hz hz' h]

/-- **Free mask bound with r distinct large-gate forms.** -/
theorem lin_mask_F (Cs Cb : List Gate) (h : Nat → Bool) (m : List Bool) (r : Nat) (F : Nat → Nat → Nat)
    (hC : ∀ x : List Bool, x.length = m.length → h (md 6 (topsum x (Cs ++ Cb))) = bit1 (cnt x))
    (hce : ∀ g, g ∈ Cs → ce m g.1 ≤ 1)
    (hF : ∀ g, g ∈ Cb → ∃ i, i < r ∧ ∀ z : List Bool, z.length = cnt m → md 6 (fm (fill m z) g.1) = md 6 (lf (F i) z)) :
    cnt m < 28 * (r + 1 + 1) := by
  have h6 : (0 : Nat) < 6 := Nat.succ_pos 5
  obtain ⟨G, hG⟩ := restrict m (cnt m) rfl Cs hce
  apply LibAccB2Forms6.b2_forms6_lin (cnt m) (r + 1)
    (fun i => match i with | 0 => lfun (dl (cnt m) G) | i + 1 => F i)
  intro x y hx hy hf
  have val : ∀ z : List Bool, z.length = cnt m →
      bit1 (cnt z) = h (md 6 (md 6 (asum G + LibAccTop6L.wz (dl (cnt m) G) z) + topsum (fill m z) Cb)) := by
    intro z hz
    rw [← tsum_eq (cnt m) z hz G, LibMod.md_add_l h6, ← hG z hz, ← topsum_app, ← cnt_fill m z hz]
    exact (hC (fill m z) (fill_len m z)).symm
  have hl : (dl (cnt m) G).length = cnt m := dl_len _ _
  have h0 : md 6 (LibAccTop6L.wz (dl (cnt m) G) x) = md 6 (LibAccTop6L.wz (dl (cnt m) G) y) := by
    rw [wz_lf _ x (by rw [hx, hl]), wz_lf _ y (by rw [hy, hl])]
    exact hf 0 (Nat.succ_pos _)
  have hs : md 6 (asum G + LibAccTop6L.wz (dl (cnt m) G) x) = md 6 (asum G + LibAccTop6L.wz (dl (cnt m) G) y) := by
    rw [← LibMod.md_add_r h6, h0, LibMod.md_add_r h6]
  rw [val x hx, val y hy, hs, big_F m r F Cb hF x y hx hy (fun i hi => hf (i + 1) (Nat.succ_lt_succ hi))]

end LibAccTop6LinF

#print axioms LibAccTop6LinF.big_F
#print axioms LibAccTop6LinF.lin_mask_F
