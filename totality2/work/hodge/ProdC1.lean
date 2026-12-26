/-
  hodge/ProdC1.lean — HODGE goal HC-T1d-2c-6e3d (the C^1 remainder clause of the Segre product map): for a product
  chain c of length at most 5, every entry i <= 3 of the remainder vector
      prodSig c (bump t b h) - prodSig c t - h prodDer c b t
  is within e |h| of 0 once |h| <= delta (prod_c1). Entry (i, j) is the remainder of the product z_i w_j with the
  product-rule derivative (hodge/ProdSeg.prod_eq, hodge/ProdDer.prodDer), which is at most L h^2
  (hodge/ProdRem.prod_rem), hence within e |h| of 0 once delta L <= e (hodge/RemDist.rem_dist); delta is the least
  of the four entry moduli.
    ent_c1     one entry from a remainder bound
    pick_d     a modulus delta with delta L <= e
    le_mono    |h| <= delta <= delta' gives |h| <= delta'
    prod_c1    the statement
  Lean 4 core plus hodge/ProdDer, hodge/ProdRem, hodge/RemDist. Proofs by hand.
-/
import hodge.ProdDer
import hodge.ProdRem
import hodge.RemDist

namespace ProdC1
open Open.HodgeF LibRat Open.RQ LibRing QLe P1Oct P1OctMap P1OctBump ProdMap LipProd OctComp TriangPt0

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **One entry: a remainder bound L h^2 with delta L <= e gives distance e |h| from 0.** -/
theorem ent_c1 (d : Nat) (f g : List Q → GQ) (f' g' : Nat → List Q → GQ) (L : Q) (hL : ratPos.nn L)
    (hR : RemOn d (fmul f g) (dmul f g f' g') L) (e δ : Q) (he : ratPos.nn e) (hde : ratPos.nn (A e (N (M δ L))))
    (t : List Q) (b : Nat) (h : Q) (hb : b < d) (ht : InSimplex d t) (ht' : InSimplex d (bump t b h))
    (hh : leQ (absQ h) δ) :
    DistC (fun _ => rem (fmul f g) (dmul f g f' g') t b h) zeroC (mulQ e (absQ h)) :=
  RemDist.rem_dist _ L h e δ hL he hh hde (hR t b h hb ht ht')

/-- **A modulus delta > 0 with delta L <= e.** -/
theorem pick_d (L e : Q) (hL : ratPos.nn L) (he : PosQ e) : ∃ δ, PosQ δ ∧ ratPos.nn (A e (N (M δ L))) := by
  obtain ⟨δ, hδ, hs⟩ := CstProd.small_pick L e hL he
  exact ⟨δ, hδ, RemDist.nn_eq' (y := A e (N (M L δ))) (by lib_ring) hs⟩

theorem le_mono (x δ δ' : Q) (hh : leQ x δ) (m : ratPos.nn (A δ' (N δ))) : leQ x δ' :=
  le_of_nn_sub (ProdDer.le_tr δ' δ x m (nn_sub_of_le hh))

theorem len_ps (c : Simp) (t : List Q) : (prodSig c t).length = 4 := by
  rw [ProdSeg.prod_eq]
  rfl

/-- **The C^1 remainder clause for the Segre product map.** -/
theorem prod_c1 (c : Simp) (hc : c.length ≤ 5) :
    ∀ e, PosQ e → ∃ δ, PosQ δ ∧ ∀ t b h, b < c.length - 1 → InSimplex (c.length - 1) t →
      InSimplex (c.length - 1) (bump t b h) → leQ (absQ h) δ → ∀ i, i ≤ 3 →
      DistC (nthD (vsubC (prodSig c (bump t b h)) (prodSig c t) h (ProdDer.prodDer c b t)) i zeroC) zeroC
        (mulQ e (absQ h)) := by
  intro e he
  have L1 : (c.map p1).length = c.length := ProdUC.len_map p1 c
  have L2 : (c.map p2).length = c.length := ProdUC.len_map p2 c
  have h1 : (c.map p1).length ≤ 5 := by rw [L1]; exact hc
  have hl : (c.map p2).length = (c.map p1).length := L2.trans L1.symm
  have hen := nn_of_pos e he
  obtain ⟨L00, hL00, r00⟩ := ProdRem.prod_rem (c.map p1) (c.map p2) h1 hl 0 0 (Nat.zero_le 1) (Nat.zero_le 1)
  obtain ⟨L01, hL01, r01⟩ := ProdRem.prod_rem (c.map p1) (c.map p2) h1 hl 0 1 (Nat.zero_le 1) (Nat.le_refl 1)
  obtain ⟨L10, hL10, r10⟩ := ProdRem.prod_rem (c.map p1) (c.map p2) h1 hl 1 0 (Nat.le_refl 1) (Nat.zero_le 1)
  obtain ⟨L11, hL11, r11⟩ := ProdRem.prod_rem (c.map p1) (c.map p2) h1 hl 1 1 (Nat.le_refl 1) (Nat.le_refl 1)
  rw [L1] at r00 r01 r10 r11
  obtain ⟨d0, hd0, q0⟩ := pick_d L00 e hL00 he
  obtain ⟨d1, hd1, q1⟩ := pick_d L01 e hL01 he
  obtain ⟨d2, hd2, q2⟩ := pick_d L10 e hL10 he
  obtain ⟨d3, hd3, q3⟩ := pick_d L11 e hL11 he
  obtain ⟨δ1, hδ1, m1, m2⟩ := FinDelta.min_pos d0 d1 hd0 hd1
  obtain ⟨δ2, hδ2, m3, m4⟩ := FinDelta.min_pos δ1 d2 hδ1 hd2
  obtain ⟨δ, hδ, m5, m6⟩ := FinDelta.min_pos δ2 d3 hδ2 hd3
  refine ⟨δ, hδ, fun t b h hb ht ht' hh i hi => ?_⟩
  have k0 := le_mono _ _ _ hh (ProdDer.le_tr _ _ _ (ProdDer.le_tr _ _ _ m1 m3) m5)
  have k1 := le_mono _ _ _ hh (ProdDer.le_tr _ _ _ (ProdDer.le_tr _ _ _ m2 m3) m5)
  have k2 := le_mono _ _ _ hh (ProdDer.le_tr _ _ _ m4 m5)
  have k3 := le_mono _ _ _ hh m6
  unfold vsubC
  have hi4 : i < 4 := Nat.lt_succ_of_le hi
  rw [len_ps c (bump t b h), nthD_range _ zeroC 4 i hi4, ProdSeg.prod_eq c (bump t b h), ProdSeg.prod_eq c t]
  match i, hi with
  | 0, _ => exact P1OctC1.distc_congr _ _ zeroC _ (fun _ => rfl) (ent_c1 _ _ _ _ _ L00 hL00 r00 e d0 hen q0 t b h hb ht ht' k0)
  | 1, _ => exact P1OctC1.distc_congr _ _ zeroC _ (fun _ => rfl) (ent_c1 _ _ _ _ _ L01 hL01 r01 e d1 hen q1 t b h hb ht ht' k1)
  | 2, _ => exact P1OctC1.distc_congr _ _ zeroC _ (fun _ => rfl) (ent_c1 _ _ _ _ _ L10 hL10 r10 e d2 hen q2 t b h hb ht ht' k2)
  | 3, _ => exact P1OctC1.distc_congr _ _ zeroC _ (fun _ => rfl) (ent_c1 _ _ _ _ _ L11 hL11 r11 e d3 hen q3 t b h hb ht ht' k3)
  | k + 4, h4 => exact absurd (Nat.le_trans (Nat.le_add_left 4 k) h4 : 4 ≤ 3) (Nat.not_succ_le_self 3)

end ProdC1

#print axioms ProdC1.ent_c1
#print axioms ProdC1.pick_d
#print axioms ProdC1.le_mono
#print axioms ProdC1.len_ps
#print axioms ProdC1.prod_c1
