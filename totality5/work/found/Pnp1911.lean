/-
  T330 piece 1911. found/Pnp1911 -- the block check gives the step of the bounded frame (route (a)-2,
  PNP_MAP note 91 progress 580, completeness step H9d1e25-10g): when the check of block jj holds for
  every consistent list covering jj on the block data (the conclusion of the checker step, chk_stepP of
  Pnp1901), and the block data agree with the fixed data at every node up to jj (AgN, Pnp1909, as
  agn_blk of Pnp1910 gives) and the skeletons agree at jj + 1, then the check holds on the fixed data
  for every consistent list covering jj whose nodes are below jj (step_move): such a list is consistent
  and covering for the block data (cons_congrB, covW_congrB), and the value, the predecessor values and
  the goal cell are the same (valW_congrB, look_congrB, qc_congr). This is the step form of the bounded
  induction frame ind_frameTB (Pnp1908).

  step_move.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1909

namespace Found.Pnp1911

set_option autoImplicit false

open Found.Pnp690 (look)
open Found.Pnp1279 (vw Cons CovW)
open Found.Pnp1283 (valW)
open Found.Pnp1285 (Qc)
open Found.Pnp752 (V2)

theorem step_move (d : V2) (pr1 pr2 : Nat -> List Nat) (F1 F2 : Nat -> List V2 -> V2) (J1 J2 : Nat -> Bool)
    (g1 g2 : Nat -> V2) (H1 H2 : Nat -> List (Prod Nat Nat)) (Acc : V2 -> Bool) (N B jj : Nat)
    (hA : forall u, u <= jj -> Found.Pnp1909.AgN pr1 pr2 F1 F2 J1 J2 g1 g2 u)
    (hpr : forall j i, i ∈ pr1 j -> i < j) (hH : H1 (jj + 1) = H2 (jj + 1))
    (hblk : forall w, Cons d pr1 F1 J1 g1 w -> CovW pr1 J1 w jj ->
      Qc F1 J1 g1 H1 Acc N jj (valW d pr1 F1 J1 g1 w jj) (look (vw d J1 g1 w) (pr1 jj))) :
    forall w, (forall e, e ∈ w -> e.1 < jj) -> w.length <= B -> Cons d pr2 F2 J2 g2 w -> CovW pr2 J2 w jj ->
      Qc F2 J2 g2 H2 Acc N jj (valW d pr2 F2 J2 g2 w jj) (look (vw d J2 g2 w) (pr2 jj)) := by
  intro w hw _ hc hcov
  have hc1 := Found.Pnp1909.cons_congrB d pr1 pr2 F1 F2 J1 J2 g1 g2 jj hA hpr w hw hc
  have hcov1 := Found.Pnp1909.covW_congrB pr1 pr2 F1 F2 J1 J2 g1 g2 jj hA hpr w jj (Nat.le_refl jj) hcov
  have q := hblk w hc1 hcov1
  rw [Found.Pnp1909.valW_congrB d pr1 pr2 F1 F2 J1 J2 g1 g2 jj hA hpr w,
    Found.Pnp1909.look_congrB d pr1 pr2 F1 F2 J1 J2 g1 g2 jj hA hpr w jj (Nat.le_refl jj)] at q
  have a := hA jj (Nat.le_refl jj)
  exact Found.Pnp1909.qc_congr F2 F1 J2 J1 g2 g1 H2 H1 Acc N jj _ _
    (fun ps => (a.2.2.2 ps).symm) a.2.1.symm a.2.2.1.symm hH.symm q

end Found.Pnp1911

#print axioms Found.Pnp1911.step_move
