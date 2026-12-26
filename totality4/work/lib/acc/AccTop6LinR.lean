/-
  lib/acc/AccTop6LinR.lean — T46 shared library, P vs NP cell 5' (round 689). **Large gates counted by a generating
  set of forms.** If every large gate's sum on fill m z agrees mod 6 with an integer (natural) combination
  sum_{i<k} c_i * lf (F i) z of k fixed forms, the free mask has fewer than 28 (k + 2) positions (lin_mask_R): the loss
  is the size of a generating set mod 6, not the number of large gates or of distinct forms.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTop6LinF
namespace LibAccTop6LinR
set_option autoImplicit false
open LibAccB2Forms (bit1)
open LibAccEisRun (cnt lf)
open LibAccTop6C (ce fm topsum Gate fill)
open LibMod (md)

def csum (c v : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => csum c v k + c k * v k

theorem csum_md (c v w : Nat → Nat) : ∀ k, (∀ i, i < k → md 6 (v i) = md 6 (w i)) → md 6 (csum c v k) = md 6 (csum c w k)
  | 0, _ => rfl
  | k + 1, h => by
    have h6 : (0 : Nat) < 6 := Nat.succ_pos 5
    show md 6 (csum c v k + c k * v k) = md 6 (csum c w k + c k * w k)
    have e : md 6 (c k * v k) = md 6 (c k * w k) := by
      rw [← LibMod.md_mul_r h6, h k (Nat.lt_succ_self k), LibMod.md_mul_r h6]
    rw [← LibMod.md_add_l h6, csum_md c v w k (fun i hi => h i (Nat.lt_succ_of_lt hi)), LibMod.md_add_l h6,
      ← LibMod.md_add_r h6, e, LibMod.md_add_r h6]

theorem big_R (m : List Bool) (k : Nat) (F : Nat → Nat → Nat) : ∀ Cb : List Gate,
    (∀ g, g ∈ Cb → ∃ c : Nat → Nat, ∀ z : List Bool, z.length = cnt m →
      md 6 (fm (fill m z) g.1) = md 6 (csum c (fun i => lf (F i) z) k)) →
    ∀ z z' : List Bool, z.length = cnt m → z'.length = cnt m →
      (∀ i, i < k → md 6 (lf (F i) z) = md 6 (lf (F i) z')) → topsum (fill m z) Cb = topsum (fill m z') Cb
  | [], _, _, _, _, _, _ => rfl
  | g :: Cb, hF, z, z', hz, hz', h => by
    obtain ⟨c, hg⟩ := hF g (List.Mem.head _)
    show g.2 (md 6 (fm (fill m z) g.1)) + topsum (fill m z) Cb = g.2 (md 6 (fm (fill m z') g.1)) + topsum (fill m z') Cb
    rw [hg z hz, hg z' hz', csum_md c _ _ k h,
      big_R m k F Cb (fun g' hg' => hF g' (List.Mem.tail _ hg')) z z' hz hz' h]

/-- **Free mask bound with a generating set of k forms.** -/
theorem lin_mask_R (Cs Cb : List Gate) (h : Nat → Bool) (m : List Bool) (k : Nat) (F : Nat → Nat → Nat)
    (hC : ∀ x : List Bool, x.length = m.length → h (md 6 (topsum x (Cs ++ Cb))) = bit1 (cnt x))
    (hce : ∀ g, g ∈ Cs → ce m g.1 ≤ 1)
    (hF : ∀ g, g ∈ Cb → ∃ c : Nat → Nat, ∀ z : List Bool, z.length = cnt m →
      md 6 (fm (fill m z) g.1) = md 6 (csum c (fun i => lf (F i) z) k)) :
    cnt m < 28 * (k + 1 + 1) := by
  have h6 : (0 : Nat) < 6 := Nat.succ_pos 5
  obtain ⟨G, hG⟩ := LibAccTop6C.restrict m (cnt m) rfl Cs hce
  apply LibAccB2Forms6.b2_forms6_lin (cnt m) (k + 1)
    (fun i => match i with | 0 => LibAccTop6Lin.lfun (LibAccTop6G.dl (cnt m) G) | i + 1 => F i)
  intro x y hx hy hf
  have val : ∀ z : List Bool, z.length = cnt m →
      bit1 (cnt z) = h (md 6 (md 6 (LibAccTop6G.asum G + LibAccTop6L.wz (LibAccTop6G.dl (cnt m) G) z)
        + topsum (fill m z) Cb)) := by
    intro z hz
    rw [← LibAccTop6G.tsum_eq (cnt m) z hz G, LibMod.md_add_l h6, ← hG z hz, ← LibAccTop6Big.topsum_app,
      ← LibAccTop6C.cnt_fill m z hz]
    exact (hC (fill m z) (LibAccTop6C.fill_len m z)).symm
  have hl : (LibAccTop6G.dl (cnt m) G).length = cnt m := LibAccTop6G.dl_len _ _
  have h0 : md 6 (LibAccTop6L.wz (LibAccTop6G.dl (cnt m) G) x) = md 6 (LibAccTop6L.wz (LibAccTop6G.dl (cnt m) G) y) := by
    rw [LibAccTop6Lin.wz_lf _ x (by rw [hx, hl]), LibAccTop6Lin.wz_lf _ y (by rw [hy, hl])]
    exact hf 0 (Nat.succ_pos _)
  have hs : md 6 (LibAccTop6G.asum G + LibAccTop6L.wz (LibAccTop6G.dl (cnt m) G) x)
      = md 6 (LibAccTop6G.asum G + LibAccTop6L.wz (LibAccTop6G.dl (cnt m) G) y) := by
    rw [← LibMod.md_add_r h6, h0, LibMod.md_add_r h6]
  rw [val x hx, val y hy, hs, big_R m k F Cb hF x y hx hy (fun i hi => hf (i + 1) (Nat.succ_lt_succ hi))]

end LibAccTop6LinR

#print axioms LibAccTop6LinR.csum
#print axioms LibAccTop6LinR.csum_md
#print axioms LibAccTop6LinR.big_R
#print axioms LibAccTop6LinR.lin_mask_R
