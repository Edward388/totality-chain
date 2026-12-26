/-
  hodge/ProdDer.lean — HODGE goal HC-T1d-2c-6e3c (the derivatives of the Segre product map): for a product chain c
  and a direction b, the product rule gives the derivative prodDer c b t = [d(z_i w_j)] = [z_i' w_j + z_i w_j'] of
  prodSig c (hodge/ProdSeg.prod_eq); for c of length at most 5 and b < c.length - 1 it is uniformly continuous
      UnifCont (c.length - 1) 3 (prodDer c b)                                                    (der_uc)
  Each entry is a sum of two products of bounded, uniformly continuous factors (hodge/OctComp.bd_val, bd_der,
  hodge/OctSmoothL.map_uc, der_uc); products of close bounded points are close (hodge/CstProd.cst_prod) and so are
  sums (cst_add, from the triangle inequality hodge/GTri.tri_sq).
    cst_add    close constant points have close sums
    le_tr      transitivity of <= in the form nn (a - b)
    prodDer    the product-rule derivative
    der_uc     the statement
  Lean 4 core plus hodge/ProdUC, hodge/GTri. Proofs by hand.
-/
import hodge.ProdUC
import hodge.GTri

namespace ProdDer
open Open.HodgeF LibRat Open.RQ LibRing QLe P1Oct P1OctMap ProdMap LipProd OctComp TriangPt0

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **Close constant points have close sums.** -/
theorem cst_add (a a' b b' : GQ) (u v : Q) (hu : ratPos.nn u) (hv : ratPos.nn v)
    (da : DistC (cst a) (cst a') u) (db : DistC (cst b) (cst b') v) :
    DistC (cst (gadd a b)) (cst (gadd a' b')) (A u v) := fun η hη => by
  have h2 : ratPos.nn (A ratR.one ratR.one) := ratPos.nn_add _ _ ex_one_nn ex_one_nn
  obtain ⟨η', hη', hs⟩ := CstProd.small_pick (A ratR.one ratR.one) η h2 hη
  obtain ⟨N1, h1⟩ := da η' hη'
  obtain ⟨N2, h2'⟩ := db η' hη'
  have q1 : ratPos.nn (A (M (A u η') (A u η')) (N (gnorm2 (gsub a a')))) :=
    nn_sub_of_le (h1 (N1 + N2) (Nat.le_add_right N1 N2))
  have q2 : ratPos.nn (A (M (A v η') (A v η')) (N (gnorm2 (gsub b b')))) :=
    nn_sub_of_le (h2' (N1 + N2) (Nat.le_add_left N2 N1))
  have hη'n := nn_of_pos η' hη'
  have hηn := nn_of_pos η hη
  have hu' := ratPos.nn_add _ _ hu hη'n
  have hv' := ratPos.nn_add _ _ hv hη'n
  have p := GTri.tri_sq (gsub a a') (gsub b b') (A u η') (A v η') hu' hv' q1 q2
  refine ⟨0, fun n _ => le_of_nn_sub ?_⟩
  show ratPos.nn (A (M (A (A u v) η) (A (A u v) η)) (N (gnorm2 (gsub (gadd a b) (gadd a' b')))))
  rw [gsub_add a b a' b']
  have hS : ratPos.nn (A (A u η') (A v η')) := ratPos.nn_add _ _ hu' hv'
  have hT : ratPos.nn (A (A u v) η) := ratPos.nn_add _ _ (ratPos.nn_add _ _ hu hv) hηn
  revert p
  generalize gnorm2 (gadd (gsub a a') (gsub b b')) = G
  intro p
  exact RemDist.nn_eq' (y := A (A (M (A (A u η') (A v η')) (A (A u η') (A v η'))) (N G))
      (M (A η (N (M (A ratR.one ratR.one) η'))) (A (A (A u v) η) (A (A u η') (A v η')))))
    (by lib_ring) (ratPos.nn_add _ _ p (ratPos.nn_mul _ _ hs (ratPos.nn_add _ _ hT hS)))

theorem le_tr (a b c : Q) (h1 : ratPos.nn (A a (N b))) (h2 : ratPos.nn (A b (N c))) : ratPos.nn (A a (N c)) :=
  RemDist.nn_eq' (y := A (A a (N b)) (A b (N c))) (by lib_ring) (ratPos.nn_add _ _ h1 h2)

/-- **One entry of the derivative: (f g)' = f' g + f g' is close at close points.** -/
theorem ent_close (f g : List Q → GQ) (f' g' : Nat → List Q → GQ) (b : Nat) (s t : List Q) (X Y D1 D2 u e : Q)
    (hX : ratPos.nn X) (hY : ratPos.nn Y) (hD1 : ratPos.nn D1) (hD2 : ratPos.nn D2) (hu' : ratPos.nn u)
    (hsm : ratPos.nn (A e (N (M (A (A (A Y D2) (A D1 X)) ratR.zero) u))))
    (bg : ratPos.nn (A (M Y Y) (N (gnorm2 (g s))))) (bf' : ratPos.nn (A (M D1 D1) (N (gnorm2 (f' b t)))))
    (bf : ratPos.nn (A (M X X) (N (gnorm2 (f t))))) (bg' : ratPos.nn (A (M D2 D2) (N (gnorm2 (g' b s)))))
    (zc : DistC (cst (f s)) (cst (f t)) u) (wc : DistC (cst (g s)) (cst (g t)) u)
    (zd : DistC (cst (f' b s)) (cst (f' b t)) u) (wd : DistC (cst (g' b s)) (cst (g' b t)) u) :
    DistC (cst (dmul f g f' g' b s)) (cst (dmul f g f' g' b t)) e := by
  have h1 : ratPos.nn (A (M u Y) (M D1 u)) := ratPos.nn_add _ _ (ratPos.nn_mul _ _ hu' hY) (ratPos.nn_mul _ _ hD1 hu')
  have h2 : ratPos.nn (A (M u D2) (M X u)) := ratPos.nn_add _ _ (ratPos.nn_mul _ _ hu' hD2) (ratPos.nn_mul _ _ hX hu')
  have p1 := CstProd.cst_prod (f' b s) (f' b t) (g s) (g t) D1 Y u hD1 hY hu' bg bf' zd wc
  have p2 := CstProd.cst_prod (f s) (f t) (g' b s) (g' b t) X D2 u hX hD2 hu' bg' bf zc wd
  have q := cst_add _ _ _ _ _ _ h1 h2 p1 p2
  have hle : ratPos.nn (A e (N (A (A (M u Y) (M D1 u)) (A (M u D2) (M X u))))) :=
    GNormBd.nn_eq _ _ (by lib_ring) hsm
  exact ProdUC.dist_up _ _ e _ (ratPos.nn_add _ _ h1 h2) hle q

/-- The product-rule derivative of the Segre product map in direction b. -/
def prodDer (c : Simp) (b : Nat) (t : List Q) : CVec :=
  [cst (dmul (fv (c.map p1) 0) (fv (c.map p2) 0) (fd (c.map p1) 0) (fd (c.map p2) 0) b t),
   cst (dmul (fv (c.map p1) 0) (fv (c.map p2) 1) (fd (c.map p1) 0) (fd (c.map p2) 1) b t),
   cst (dmul (fv (c.map p1) 1) (fv (c.map p2) 0) (fd (c.map p1) 1) (fd (c.map p2) 0) b t),
   cst (dmul (fv (c.map p1) 1) (fv (c.map p2) 1) (fd (c.map p1) 1) (fd (c.map p2) 1) b t)]

set_option maxHeartbeats 1000000 in
theorem len_pd (c : Simp) (b : Nat) (t : List Q) : (prodDer c b t).length = 3 + 1 := rfl

/-- **The derivatives of the Segre product map are uniformly continuous.** -/
theorem der_uc (c : Simp) (hc : c.length ≤ 5) (b : Nat) (hb : b < c.length - 1) :
    UnifCont (c.length - 1) 3 (prodDer c b) := by
  have L1 : (c.map p1).length = c.length := ProdUC.len_map p1 c
  have L2 : (c.map p2).length = c.length := ProdUC.len_map p2 c
  have u1 := OctSmoothL.map_uc (c.map p1) (by rw [L1]; exact hc)
  have u2 := OctSmoothL.map_uc (c.map p2) (by rw [L2]; exact hc)
  have w1 := OctSmoothL.der_uc (c.map p1) (by rw [L1]; exact hc) b
  have w2 := OctSmoothL.der_uc (c.map p2) (by rw [L2]; exact hc) b
  obtain ⟨X, hX, bX⟩ := bd_val (c.map p1) (by rw [L1]; exact hc)
  obtain ⟨Y, hY, bY⟩ := bd_val (c.map p2) (by rw [L2]; exact hc)
  obtain ⟨D1, hD1, bD1⟩ := bd_der (c.map p1) (by rw [L1]; exact hc)
  obtain ⟨D2, hD2, bD2⟩ := bd_der (c.map p2) (by rw [L2]; exact hc)
  rw [L1] at u1 w1 bX bD1
  rw [L2] at u2 w2 bY bD2
  refine ⟨fun t _ => ⟨len_pd c b t, fun z hz => ?_⟩, fun e he => ?_⟩
  · exact ProdUC.mem4 CauchyC _ _ _ _ z (P1OctPt.cauchy_cst _) (P1OctPt.cauchy_cst _) (P1OctPt.cauchy_cst _)
      (P1OctPt.cauchy_cst _) hz
  · have hK : ratPos.nn (A (A (A Y D2) (A D1 X)) ratR.zero) :=
      ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ hY hD2) (ratPos.nn_add _ _ hD1 hX)) ratPos.nn_zero
    obtain ⟨u, hu, hsm⟩ := CstProd.small_pick _ e hK he
    obtain ⟨d1, hd1, k1⟩ := u1.2 u hu
    obtain ⟨d2, hd2, k2⟩ := u2.2 u hu
    obtain ⟨d3, hd3, k3⟩ := w1.2 u hu
    obtain ⟨d4, hd4, k4⟩ := w2.2 u hu
    obtain ⟨δ1, hδ1, m1, m2⟩ := FinDelta.min_pos d1 d2 hd1 hd2
    obtain ⟨δ2, hδ2, m3, m4⟩ := FinDelta.min_pos δ1 d3 hδ1 hd3
    obtain ⟨δ, hδ, m5, m6⟩ := FinDelta.min_pos δ2 d4 hδ2 hd4
    refine ⟨δ, hδ, fun s t hs ht hst => ?_⟩
    have v1 := k1 s t hs ht (OkClose.close_mono s t d1 δ (le_tr _ _ _ (le_tr _ _ _ m1 m3) m5) hst)
    have v2 := k2 s t hs ht (OkClose.close_mono s t d2 δ (le_tr _ _ _ (le_tr _ _ _ m2 m3) m5) hst)
    have v3 := k3 s t hs ht (OkClose.close_mono s t d3 δ (le_tr _ _ _ m4 m5) hst)
    have v4 := k4 s t hs ht (OkClose.close_mono s t d4 δ m6 hst)
    have zc : ∀ i, i ≤ 1 → DistC (cst (fv (c.map p1) i s)) (cst (fv (c.map p1) i t)) u := fun i hi => by
      have q := v1.2 i (by rw [P1OctC1.len_sig]; exact Nat.lt_succ_of_le hi)
      rw [map_eq _ s i hi, map_eq _ t i hi] at q
      exact q
    have wc : ∀ j, j ≤ 1 → DistC (cst (fv (c.map p2) j s)) (cst (fv (c.map p2) j t)) u := fun j hj => by
      have q := v2.2 j (by rw [P1OctC1.len_sig]; exact Nat.lt_succ_of_le hj)
      rw [map_eq _ s j hj, map_eq _ t j hj] at q
      exact q
    have zd : ∀ i, i ≤ 1 → DistC (cst (fd (c.map p1) i b s)) (cst (fd (c.map p1) i b t)) u := fun i hi => by
      have q := v3.2 i (by rw [len_der]; exact Nat.lt_succ_of_le hi)
      rw [der_eq _ b s i hi, der_eq _ b t i hi] at q
      exact q
    have wd : ∀ j, j ≤ 1 → DistC (cst (fd (c.map p2) j b s)) (cst (fd (c.map p2) j b t)) u := fun j hj => by
      have q := v4.2 j (by rw [len_der]; exact Nat.lt_succ_of_le hj)
      rw [der_eq _ b s j hj, der_eq _ b t j hj] at q
      exact q
    have hu' := nn_of_pos u hu
    have key : ∀ i j, i ≤ 1 → j ≤ 1 →
        DistC (cst (dmul (fv (c.map p1) i) (fv (c.map p2) j) (fd (c.map p1) i) (fd (c.map p2) j) b s))
          (cst (dmul (fv (c.map p1) i) (fv (c.map p2) j) (fd (c.map p1) i) (fd (c.map p2) j) b t)) e :=
      fun i j hi hj => ent_close _ _ _ _ b s t X Y D1 D2 u e hX hY hD1 hD2 hu' hsm
        (bY j hj s hs) (bD1 b hb i hi t ht) (bX i hi t ht) (bD2 b hb j hj s hs) (zc i hi) (wc j hj) (zd i hi) (wd j hj)
    refine ⟨(len_pd c b s).trans (len_pd c b t).symm, fun i hi => ?_⟩
    rw [len_pd c b s] at hi
    match i, hi with
    | 0, _ => exact key 0 0 (Nat.zero_le 1) (Nat.zero_le 1)
    | 1, _ => exact key 0 1 (Nat.zero_le 1) (Nat.le_refl 1)
    | 2, _ => exact key 1 0 (Nat.le_refl 1) (Nat.zero_le 1)
    | 3, _ => exact key 1 1 (Nat.le_refl 1) (Nat.le_refl 1)
    | k + 4, h => exact absurd (Nat.le_trans (Nat.le_add_left 5 k) h : 5 ≤ 4) (Nat.not_succ_le_self 4)

end ProdDer

#print axioms ProdDer.cst_add
#print axioms ProdDer.le_tr
#print axioms ProdDer.ent_close
#print axioms ProdDer.prodDer
#print axioms ProdDer.len_pd
#print axioms ProdDer.der_uc
