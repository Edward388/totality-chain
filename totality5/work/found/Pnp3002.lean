/-
  T330 piece 3002. found/Pnp3002 -- cell 3, step C3-7 (s3, TL6e): value bounds (VB) for the basic operations.
  If the numbers met stay at most M with 6M + 2 <= V and 8 <= V, the basic operations of Pnp2986 satisfy VB V
  (vb_add, vb_sub, vb_pred, vb_isZ, vb_ble, vb_blt, vb_and, vb_or, vb_not, vb_beq), given VB V of their arguments.
  With tsz_of_VB (Pnp3001) this bounds the computed size of every term built from them.
    * nb, bb, sub_le', add_step, sub_acc, vb_add, vb_sub, vb_pred, vb_isZ, vb_ble, vb_blt, vb_and, vb_or, vb_not, vb_beq.
  CIC dependence: none.
-/
import found.Pnp3001
import found.Pnp2986
namespace Found.Pnp3002
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2986
open Found.Pnp2999 (cvN_le cvB_le)
open Found.Pnp3001 (VB)

section
variable {G : List Ty} (M V : Nat)

theorem nb (hM : 6 * M + 2 <= V) (m : Nat) (h : m <= M) : (cV (vcN m)).length <= V :=
  Nat.le_trans (cvN_le m M h) hM

theorem bb (h8 : 8 <= V) (b : Bool) : (cV (vcB b)).length <= V := Nat.le_trans (cvB_le b) h8

theorem sub_le' : forall x y : Nat, x - y <= x
  | _, 0 => Nat.le_refl _
  | x, y + 1 => Nat.le_trans (Nat.pred_le (x - y)) (sub_le' x y)

theorem add_step (hM : 6 * M + 2 <= V) (x j b : Nat) (hj : Nat.lt j b) (hs : Nat.le (Nat.add x b) M) :
    (cV (vcN (Nat.succ (nrec x (fun _ acc => Nat.succ acc) j)))).length <= V /\
    (cV (vcN (nrec x (fun _ acc => Nat.succ acc) j))).length <= V := by
  rw [nrec_add]
  exact ⟨nb M V hM _ (Nat.le_trans (Nat.add_le_add_left hj x) hs),
    nb M V hM _ (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hj) x) hs)⟩

theorem sub_acc (x j : Nat) (h : Nat.le x M) : Nat.le (nrec x (fun _ acc => ncase 0 (fun i => i) acc) j) M := by
  rw [nrec_sub]; exact Nat.le_trans (sub_le' _ _) h

theorem vb_add (hM : 6 * M + 2 <= V) (a b : Tm G .nat) (r : Env G) (ha : VB V a r) (hb : VB V b r)
    (hs : Nat.le (Nat.add (den a r) (den b r)) M) : VB V (addT a b) r := by
  refine ⟨?_, hb, ha, fun j hj => ⟨?_, ?_⟩⟩
  · show (cV (vcN (den (addT a b) r))).length <= V
    rw [den_add]; exact nb M V hM _ hs
  · exact (add_step M V hM (den a r) j (den b r) hj hs).1
  · exact (add_step M V hM (den a r) j (den b r) hj hs).2

theorem vb_pred (hM : 6 * M + 2 <= V) (a : Tm G .nat) (r : Env G) (ha : VB V a r) (haM : Nat.le (den a r) M) :
    VB V (predT a) r := by
  refine ⟨?_, ha, nb M V hM 0 (Nat.zero_le _), fun i hi => ?_⟩
  · show (cV (vcN (den (predT a) r))).length <= V
    rw [den_pred]; exact nb M V hM _ (Nat.le_trans (Nat.pred_le _) haM)
  · show (cV (vcN i)).length <= V
    have e : Nat.succ i <= M := Eq.mpr (congrArg (fun m => m <= M) hi) haM
    exact nb M V hM _ (Nat.le_trans (Nat.le_succ i) e)

theorem vb_sub (hM : 6 * M + 2 <= V) (a b : Tm G .nat) (r : Env G) (ha : VB V a r) (hb : VB V b r)
    (haM : Nat.le (den a r) M) : VB V (subT a b) r := by
  refine ⟨?_, hb, ha, fun j _ => ?_⟩
  · show (cV (vcN (den (subT a b) r))).length <= V
    rw [den_sub]; exact nb M V hM _ (Nat.le_trans (sub_le' _ _) haM)
  · have hacc := sub_acc M (den a r) j haM
    exact vb_pred M V hM (.var .z) _ (nb M V hM _ hacc) hacc

theorem vb_isZ (h8 : 8 <= V) (a : Tm G .nat) (r : Env G) (ha : VB V a r) : VB V (isZT a) r :=
  ⟨bb V h8 _, ha, bb V h8 true, fun _ _ => bb V h8 false⟩

theorem vb_ble (h8 : 8 <= V) (hM : 6 * M + 2 <= V) (a b : Tm G .nat) (r : Env G) (ha : VB V a r) (hb : VB V b r)
    (haM : Nat.le (den a r) M) : VB V (bleT a b) r :=
  vb_isZ V h8 (subT a b) r (vb_sub M V hM a b r ha hb haM)

theorem vb_blt (h8 : 8 <= V) (hM : 6 * M + 2 <= V) (a b : Tm G .nat) (r : Env G) (ha : VB V a r) (hb : VB V b r)
    (haM : Nat.le (Nat.succ (den a r)) M) : VB V (bltT a b) r :=
  vb_ble M V h8 hM (.succ a) b r ⟨nb M V hM _ haM, ha⟩ hb haM

theorem vb_and (h8 : 8 <= V) (x y : Tm G .bool) (r : Env G) (hx : VB V x r) (hy : VB V y r) : VB V (andT x y) r :=
  ⟨bb V h8 _, hx, hy, bb V h8 false⟩

theorem vb_or (h8 : 8 <= V) (x y : Tm G .bool) (r : Env G) (hx : VB V x r) (hy : VB V y r) : VB V (orT x y) r :=
  ⟨bb V h8 _, hx, bb V h8 true, hy⟩

theorem vb_not (h8 : 8 <= V) (x : Tm G .bool) (r : Env G) (hx : VB V x r) : VB V (notT x) r :=
  ⟨bb V h8 _, hx, bb V h8 false, bb V h8 true⟩

theorem vb_beq (h8 : 8 <= V) (hM : 6 * M + 2 <= V) (a b : Tm G .nat) (r : Env G) (ha : VB V a r) (hb : VB V b r)
    (haM : Nat.le (den a r) M) (hbM : Nat.le (den b r) M) : VB V (beqT a b) r :=
  vb_and V h8 _ _ r (vb_ble M V h8 hM a b r ha hb haM) (vb_ble M V h8 hM b a r hb ha hbM)

end
end Found.Pnp3002

#print axioms Found.Pnp3002.nb
#print axioms Found.Pnp3002.bb
#print axioms Found.Pnp3002.sub_le'
#print axioms Found.Pnp3002.add_step
#print axioms Found.Pnp3002.sub_acc
#print axioms Found.Pnp3002.vb_add
#print axioms Found.Pnp3002.vb_pred
#print axioms Found.Pnp3002.vb_sub
#print axioms Found.Pnp3002.vb_isZ
#print axioms Found.Pnp3002.vb_ble
#print axioms Found.Pnp3002.vb_blt
#print axioms Found.Pnp3002.vb_and
#print axioms Found.Pnp3002.vb_or
#print axioms Found.Pnp3002.vb_not
#print axioms Found.Pnp3002.vb_beq
