/-
  hodge/ProdUC.lean — HODGE goal HC-T1d-2c-6e3b (the Segre product map is uniformly continuous): for a product chain
  c of length at most 5, the map t |-> prodSig c t of hodge/ProdMap into C^4 is uniformly continuous on the simplex
      UnifCont (c.length - 1) 3 (prodSig c)                                                       (prod_uc)
  Each coordinate is z_i w_j (hodge/ProdSeg.prod_eq); the factors are uniformly continuous and bounded
  (hodge/OctSmoothL.map_uc, hodge/OctComp.bd_val), and products of close bounded constant points are close
  (hodge/CstProd.cst_prod). The modulus is the smaller of the two factor moduli at e / (X + Y + 1).
    len_map     length of a mapped list
    dist_up     DistC is monotone in the distance
    mem4        a property of every entry of a four-entry list
    prod_uc     the statement
  Lean 4 core plus hodge/ProdSeg, hodge/CstProd, hodge/OkClose. Proofs by hand.
-/
import hodge.ProdSeg
import hodge.CstProd
import hodge.OkClose

namespace ProdUC
open Open.HodgeF LibRat Open.RQ LibRing P1Oct P1OctMap ProdMap LipProd OctComp

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem len_map {α β : Type} (f : α → β) : ∀ l : List α, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => by
    show (l.map f).length + 1 = l.length + 1
    rw [len_map f l]

/-- **DistC is monotone in the distance.** -/
theorem dist_up (z w : CR) (e e' : Q) (he' : ratPos.nn e') (h : ratPos.nn (A e (N e'))) (hd : DistC z w e') :
    DistC z w e := fun η hη => by
  obtain ⟨N0, hN⟩ := hd η hη
  refine ⟨N0, fun n hn => ?_⟩
  have h1 := QLe.nn_sub_of_le (hN n hn)
  have hη' := TriangPt0.nn_of_pos η hη
  have he := GNormBd.nn_eq e (A (A e (N e')) e') (by lib_ring) (ratPos.nn_add _ _ h he')
  have h2 := ratPos.nn_mul _ _ h (ratPos.nn_add _ _ (ratPos.nn_add _ _ he he') (ratPos.nn_add _ _ hη' hη'))
  apply QLe.le_of_nn_sub
  revert h1 h2
  generalize gnorm2 (gsub (z n) (w n)) = g
  intro h1 h2
  exact GNormBd.nn_eq _ _ (by
      show A (M (A e η) (A e η)) (N g)
        = A (M (A e (N e')) (A (A e e') (A η η))) (A (M (A e' η) (A e' η)) (N g))
      lib_ring) (ratPos.nn_add _ _ h2 h1)

theorem mem4 (P : CR → Prop) (a b c d x : CR) (ha : P a) (hb : P b) (hc : P c) (hd : P d)
    (hx : x ∈ [a, b, c, d]) : P x := by
  cases hx with
  | head => exact ha
  | tail _ h1 =>
    cases h1 with
    | head => exact hb
    | tail _ h2 =>
      cases h2 with
      | head => exact hc
      | tail _ h3 =>
        cases h3 with
        | head => exact hd
        | tail _ h4 => exact nomatch h4

/-- **The Segre product map is uniformly continuous.** -/
theorem prod_uc (c : Simp) (hc : c.length ≤ 5) : UnifCont (c.length - 1) 3 (prodSig c) := by
  have L1 : (c.map p1).length = c.length := len_map p1 c
  have L2 : (c.map p2).length = c.length := len_map p2 c
  have u1 := OctSmoothL.map_uc (c.map p1) (by rw [L1]; exact hc)
  have u2 := OctSmoothL.map_uc (c.map p2) (by rw [L2]; exact hc)
  obtain ⟨X, hX, bX⟩ := bd_val (c.map p1) (by rw [L1]; exact hc)
  obtain ⟨Y, hY, bY⟩ := bd_val (c.map p2) (by rw [L2]; exact hc)
  rw [L1] at u1 bX
  rw [L2] at u2 bY
  refine ⟨fun t _ => ⟨by rw [ProdSeg.prod_eq]; rfl, fun z hz => ?_⟩, fun e he => ?_⟩
  · rw [ProdSeg.prod_eq] at hz
    exact mem4 CauchyC _ _ _ _ z (P1OctPt.cauchy_cst _) (P1OctPt.cauchy_cst _) (P1OctPt.cauchy_cst _)
      (P1OctPt.cauchy_cst _) hz
  · obtain ⟨u, hu, hsm⟩ := CstProd.small_pick (A X Y) e (ratPos.nn_add _ _ hX hY) he
    obtain ⟨d1, hd1, k1⟩ := u1.2 u hu
    obtain ⟨d2, hd2, k2⟩ := u2.2 u hu
    obtain ⟨δ, hδ, m1, m2⟩ := FinDelta.min_pos d1 d2 hd1 hd2
    refine ⟨δ, hδ, fun s t hs ht hst => ?_⟩
    have v1 := k1 s t hs ht (OkClose.close_mono s t d1 δ m1 hst)
    have v2 := k2 s t hs ht (OkClose.close_mono s t d2 δ m2 hst)
    have zc : ∀ i, i ≤ 1 → DistC (cst (fv (c.map p1) i s)) (cst (fv (c.map p1) i t)) u := fun i hi => by
      have q := v1.2 i (by rw [P1OctC1.len_sig]; exact Nat.lt_succ_of_le hi)
      rw [map_eq _ s i hi, map_eq _ t i hi] at q
      exact q
    have wc : ∀ j, j ≤ 1 → DistC (cst (fv (c.map p2) j s)) (cst (fv (c.map p2) j t)) u := fun j hj => by
      have q := v2.2 j (by rw [P1OctC1.len_sig]; exact Nat.lt_succ_of_le hj)
      rw [map_eq _ s j hj, map_eq _ t j hj] at q
      exact q
    have hu' := TriangPt0.nn_of_pos u hu
    have key : ∀ i j, i ≤ 1 → j ≤ 1 →
        DistC (cst (fmul (fv (c.map p1) i) (fv (c.map p2) j) s)) (cst (fmul (fv (c.map p1) i) (fv (c.map p2) j) t)) e :=
      fun i j hi hj => dist_up _ _ e (A (M u Y) (M X u))
        (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hu' hY) (ratPos.nn_mul _ _ hX hu'))
        (GNormBd.nn_eq _ _ (by lib_ring) hsm)
        (CstProd.cst_prod _ _ _ _ X Y u hX hY hu' (bY j hj s hs) (bX i hi t ht) (zc i hi) (wc j hj))
    refine ⟨by rw [ProdSeg.prod_eq, ProdSeg.prod_eq]; rfl, fun i hi => ?_⟩
    rw [ProdSeg.prod_eq] at hi
    rw [ProdSeg.prod_eq, ProdSeg.prod_eq]
    match i, hi with
    | 0, _ => exact key 0 0 (Nat.zero_le 1) (Nat.zero_le 1)
    | 1, _ => exact key 0 1 (Nat.zero_le 1) (Nat.le_refl 1)
    | 2, _ => exact key 1 0 (Nat.le_refl 1) (Nat.zero_le 1)
    | 3, _ => exact key 1 1 (Nat.le_refl 1) (Nat.le_refl 1)
    | k + 4, h => exact absurd (Nat.le_trans (Nat.le_add_left 5 k) h : 5 ≤ 4) (Nat.not_succ_le_self 4)

end ProdUC

#print axioms ProdUC.len_map
#print axioms ProdUC.dist_up
#print axioms ProdUC.mem4
#print axioms ProdUC.prod_uc
