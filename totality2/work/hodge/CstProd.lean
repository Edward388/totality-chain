/-
  hodge/CstProd.lean — HODGE goal HC-T1d-2c-6e3a (products of close constant points are close): for complex rationals
  a, a', b, b' with |b| <= Y, |a'| <= X, if the constant sequences a, a' and b, b' are u-close in the sense of DistC
  (stmt/hodgef/Proj), then the constant sequences a b and a' b' are (u Y + X u)-close:
      DistC (cst a) (cst a') u,  DistC (cst b) (cst b') u   =>   DistC (cst (a b)) (cst (a' b')) (u Y + X u)   (cst_prod)
  The slack eta of the target is met with eta' > 0, (X + Y) eta' <= eta (small_pick, eta' = eta / (X + Y + 1)), and the
  product bound hodge/GProd.prod_bd. This is the uniform continuity of the Segre coordinates z_i w_j of
  hodge/ProdSeg from that of the octahedral coordinates.
    small_pick, cst_prod
  Lean 4 core plus hodge/GProd, hodge/CoefClose, hodge/LoDir2. Proofs by hand.
-/
import hodge.GProd
import hodge.CoefClose
import hodge.LoDir2
import hodge.RemDist
import hodge.P1OctMap
import hodge.OneLe

namespace CstProd
open Open.HodgeF LibRat Open.RQ LibRing QLe P1OctMap TriangPt0

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **For K >= 0 and eta > 0 some eta' > 0 has K eta' <= eta.** -/
theorem small_pick (K η : Q) (hK : ratPos.nn K) (hη : PosQ η) :
    ∃ η', PosQ η' ∧ ratPos.nn (A η (N (M K η'))) := by
  have hp := CoefClose.pos_add1 K hK
  have hz := QAbs.ne_of_pos _ hp
  have hv : PosQ (invQ (A K ratR.one)) :=
    QAbs.pos_of _ (LoDir2.nn_inv _ (ratPos.nn_add _ _ hK ex_one_nn)) (fun h => by
      have m := mul_invQ (A K ratR.one) hz
      have m' : M (A K ratR.one) (invQ (A K ratR.one)) = ratR.one := m
      rw [h] at m'
      have z : M (A K ratR.one) zeroQ = ratR.zero := by
        show M (A K ratR.one) ratR.zero = ratR.zero
        lib_ring
      rw [z] at m'
      exact OneLe.one_ne_zero m'.symm)
  refine ⟨M η (invQ (A K ratR.one)), UpPick.pos_mul2 _ _ hη hv, ?_⟩
  have m : M (A K ratR.one) (invQ (A K ratR.one)) = ratR.one := mul_invQ (A K ratR.one) hz
  have hηn := nn_of_pos η hη
  have hvn := nn_of_pos _ hv
  revert m hvn
  generalize invQ (A K ratR.one) = v
  intro m hvn
  have e : A η (N (M K (M η v))) = A (M η (A ratR.one (N (M (A K ratR.one) v)))) (M η v) := by lib_ring
  rw [e, m]
  have e2 : A (M η (A ratR.one (N ratR.one))) (M η v) = M η v := by lib_ring
  rw [e2]
  exact ratPos.nn_mul _ _ hηn hvn

/-- **Products of close constant points are close.** -/
theorem cst_prod (a a' b b' : GQ) (X Y u : Q) (hX : ratPos.nn X) (hY : ratPos.nn Y) (hu : ratPos.nn u)
    (hb : ratPos.nn (A (M Y Y) (N (gnorm2 b)))) (ha' : ratPos.nn (A (M X X) (N (gnorm2 a'))))
    (da : DistC (cst a) (cst a') u) (db : DistC (cst b) (cst b') u) :
    DistC (cst (gmul a b)) (cst (gmul a' b')) (A (M u Y) (M X u)) := fun η hη => by
  obtain ⟨η', hη', hs⟩ := small_pick (A X Y) η (ratPos.nn_add _ _ hX hY) hη
  obtain ⟨N1, h1⟩ := da η' hη'
  obtain ⟨N2, h2⟩ := db η' hη'
  have q1 : ratPos.nn (A (M (A u η') (A u η')) (N (gnorm2 (gsub a a')))) :=
    nn_sub_of_le (h1 (N1 + N2) (Nat.le_add_right N1 N2))
  have q2 : ratPos.nn (A (M (A u η') (A u η')) (N (gnorm2 (gsub b b')))) :=
    nn_sub_of_le (h2 (N1 + N2) (Nat.le_add_left N2 N1))
  have hη'n := nn_of_pos η' hη'
  have hηn := nn_of_pos η hη
  have hu' := ratPos.nn_add _ _ hu hη'n
  have p := GProd.prod_bd a a' b b' X Y (A u η') (A u η') hX hY hu' hu' q1 hb ha' q2
  refine ⟨0, fun n _ => le_of_nn_sub ?_⟩
  show ratPos.nn (A (M (A (A (M u Y) (M X u)) η) (A (A (M u Y) (M X u)) η)) (N (gnorm2 (gsub (gmul a b) (gmul a' b')))))
  have hS : ratPos.nn (A (M (A u η') Y) (M X (A u η'))) :=
    ratPos.nn_add _ _ (ratPos.nn_mul _ _ hu' hY) (ratPos.nn_mul _ _ hX hu')
  have hT : ratPos.nn (A (A (M u Y) (M X u)) η) :=
    ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hu hY) (ratPos.nn_mul _ _ hX hu)) hηn
  revert p hS hT hs
  generalize gnorm2 (gsub (gmul a b) (gmul a' b')) = G
  intro hs p hS hT
  exact RemDist.nn_eq' (y := A (A (M (A (M (A u η') Y) (M X (A u η'))) (A (M (A u η') Y) (M X (A u η')))) (N G))
      (M (A η (N (M (A X Y) η'))) (A (A (A (M u Y) (M X u)) η) (A (M (A u η') Y) (M X (A u η'))))))
    (by lib_ring) (ratPos.nn_add _ _ p (ratPos.nn_mul _ _ hs (ratPos.nn_add _ _ hT hS)))

end CstProd

#print axioms CstProd.small_pick
#print axioms CstProd.cst_prod
