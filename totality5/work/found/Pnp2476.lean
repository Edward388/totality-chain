/-
  T330 piece 2476. found/Pnp2476 -- W37 tool (i'), step 1: an exact MOD_9 gate over F_3 (Lucas digits).
  Walls avoided: W44 (no approximation; the measure stays exact), W43 (the gate cost does not depend on the fan-in
  through a product, only through the total input length), B6/W38 (no MOD_2 above the bottom), W8.
  For the inputs of a gate, the elementary symmetric values (e1, e2, e3) over F_3 follow the update
  upd v (a, b, c) = (a + v, b + v a, c + v b); along the count r they run through tri r = (binom(r,1), binom(r,2),
  binom(r,3)) mod 3, which has period 9 (step9), so they are a function of the residue counter cntM x 9 (trip_inv).
  On the nine residues, r = 0 iff e1 = e3 = 0 (Lucas), so emb (MOD_9 gate) = 1 - (1 - e1^2)(1 - e3^2) (mod9_val).
  With inputs given as exact character lists (Pnp2471 atoms), e1, e2, e3 are character sums of length at most S, S^2,
  S^3 for S the total input length (e_len), so the MOD_9 gate is again an exact sparse atom (mod9_ok, len9).
    * upd, step, tri, step9, tri9, eq_of_beq9, tri_wrap, lt9, cnt_lt, trip, upd0, trip_inv, fin, fin9, mod9_val, e2R, e3R, e1_ok, e2_ok, e3_ok,
      ar2, ar3, len_e2, len_e3, rep9, mod9_ok, len9, atom9, atom9_ok.
  CIC dependence: none.
-/
import found.Pnp2475
import lib.Semi
namespace Found.Pnp2476
set_option autoImplicit false
open Found.Pnp815 (AF AFL evA cntM wrapM)
open Found.Pnp2466
open Found.Pnp2466.Z3
open Found.Pnp2467 (prodL len_prod len_app)
open Found.Pnp2468 (emb sumZ)
open Found.Pnp2469 (E scale sumF sumF_app sumF_prod sumF_scale len_scale)
open Found.Pnp2471 (CG CGL toAG toAGL VG VGL repG repGS repG_ok repGS_ok repG_len repGS_len bndG sBG)

def upd (v : Z3) (t : Prod Z3 (Prod Z3 Z3)) : Prod Z3 (Prod Z3 Z3) :=
  (zadd v t.1, (zadd t.2.1 (zmul v t.1), zadd t.2.2 (zmul v t.2.1)))

def step (t : Prod Z3 (Prod Z3 Z3)) : Prod Z3 (Prod Z3 Z3) := upd a1 t

def tri : Nat -> Prod Z3 (Prod Z3 Z3)
  | 0 => (a0, (a0, a0))
  | r + 1 => step (tri r)

theorem step9 : forall a b c : Z3,
    step (step (step (step (step (step (step (step (step (a, (b, c)))))))))) = (a, (b, c)) := by
  intro a b c; cases a <;> cases b <;> cases c <;> rfl

theorem tri9 : tri 9 = tri 0 := rfl

theorem eq_of_beq9 : forall r : Nat, Nat.beq (r + 1) 9 = true -> r = 8
  | 0, h => Bool.noConfusion h
  | 1, h => Bool.noConfusion h
  | 2, h => Bool.noConfusion h
  | 3, h => Bool.noConfusion h
  | 4, h => Bool.noConfusion h
  | 5, h => Bool.noConfusion h
  | 6, h => Bool.noConfusion h
  | 7, h => Bool.noConfusion h
  | 8, _ => rfl
  | r + 9, h => by
    have e : Nat.beq (r + 9 + 1) 9 = Nat.beq (r + 1) 0 := rfl
    rw [e] at h; exact Bool.noConfusion h

theorem tri_wrap (r : Nat) : tri (wrapM 9 (r + 1)) = step (tri r) := by
  show tri (match Nat.beq (r + 1) 9 with | true => 0 | false => r + 1) = step (tri r)
  cases h : Nat.beq (r + 1) 9 with
  | false => rfl
  | true => rw [eq_of_beq9 r h]; rfl

theorem lt9 : forall r : Nat, r < 9 -> Nat.beq (r + 1) 9 = false -> r + 1 < 9
  | 0, _, _ => Nat.le_of_ble_eq_true rfl
  | 1, _, _ => Nat.le_of_ble_eq_true rfl
  | 2, _, _ => Nat.le_of_ble_eq_true rfl
  | 3, _, _ => Nat.le_of_ble_eq_true rfl
  | 4, _, _ => Nat.le_of_ble_eq_true rfl
  | 5, _, _ => Nat.le_of_ble_eq_true rfl
  | 6, _, _ => Nat.le_of_ble_eq_true rfl
  | 7, _, _ => Nat.le_of_ble_eq_true rfl
  | 8, _, h => Bool.noConfusion h
  | r + 9, hr, _ => absurd hr (Nat.not_lt_of_le (Nat.le_add_left 9 r))

theorem cnt_lt (x : Nat -> Bool) : forall l : AFL, cntM x 9 l < 9
  | .nil => Nat.succ_le_succ (Nat.zero_le _)
  | .cons f l => by
    show (match evA x f with | true => wrapM 9 (cntM x 9 l + 1) | false => cntM x 9 l) < 9
    cases evA x f with
    | false => exact cnt_lt x l
    | true =>
      show (match Nat.beq (cntM x 9 l + 1) 9 with | true => 0 | false => cntM x 9 l + 1) < 9
      cases h : Nat.beq (cntM x 9 l + 1) 9 with
      | true => exact Nat.succ_le_succ (Nat.zero_le _)
      | false => exact lt9 _ (cnt_lt x l) h

/-- The symmetric values of the inputs. -/
def trip (x : Nat -> Bool) : AFL -> Prod Z3 (Prod Z3 Z3)
  | .nil => (a0, (a0, a0))
  | .cons f l => upd (emb (evA x f)) (trip x l)

theorem upd0 : forall t : Prod Z3 (Prod Z3 Z3), upd a0 t = t := by
  intro t; cases t with
  | mk a bc => cases bc with
    | mk b c => cases a <;> cases b <;> cases c <;> rfl

/-- **The symmetric values are a function of the residue counter.** -/
theorem trip_inv (x : Nat -> Bool) : forall l : AFL, trip x l = tri (cntM x 9 l)
  | .nil => rfl
  | .cons f l => by
    show upd (emb (evA x f)) (trip x l) =
      tri (match evA x f with | true => wrapM 9 (cntM x 9 l + 1) | false => cntM x 9 l)
    rw [trip_inv x l]
    cases evA x f with
    | false => exact upd0 _
    | true => exact (tri_wrap _).symm

def fin (t : Prod Z3 (Prod Z3 Z3)) : Z3 :=
  zadd a1 (zmul a2 (zmul (zadd a1 (zmul a2 (zmul t.1 t.1))) (zadd a1 (zmul a2 (zmul t.2.2 t.2.2)))))

/-- **Lucas on the nine residues**: the residue is 0 iff e1 = e3 = 0. -/
theorem fin9 : forall r : Nat, r < 9 -> emb (match r with | 0 => false | _ + 1 => true) = fin (tri r)
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | r + 9, hr => absurd hr (Nat.not_lt_of_le (Nat.le_add_left 9 r))

theorem mod9_val (x : Nat -> Bool) (l : AFL) : emb (evA x (.modG 9 l)) = fin (trip x l) := by
  show emb (match cntM x 9 l with | 0 => false | _ + 1 => true) = fin (trip x l)
  rw [trip_inv]
  exact fin9 _ (cnt_lt x l)

def e2R : CGL -> List (Prod Z3 (Nat -> Bool))
  | .nil => []
  | .cons f l => e2R l ++ prodL (repG f) (repGS l)

def e3R : CGL -> List (Prod Z3 (Nat -> Bool))
  | .nil => []
  | .cons f l => e3R l ++ prodL (repG f) (e2R l)

theorem e1_ok (n : Nat) (x : Nat -> Bool) : forall l : CGL, VGL n l -> (trip x (toAGL l)).1 = sumF n (repGS l) x
  | .nil, _ => rfl
  | .cons f l, hv => by
    show zadd (emb (evA x (toAG f))) (trip x (toAGL l)).1 = sumF n (repG f ++ repGS l) x
    rw [sumF_app, e1_ok n x l hv.2, repG_ok n x f hv.1]

theorem e2_ok (n : Nat) (x : Nat -> Bool) : forall l : CGL, VGL n l -> (trip x (toAGL l)).2.1 = sumF n (e2R l) x
  | .nil, _ => rfl
  | .cons f l, hv => by
    show zadd (trip x (toAGL l)).2.1 (zmul (emb (evA x (toAG f))) (trip x (toAGL l)).1) =
      sumF n (e2R l ++ prodL (repG f) (repGS l)) x
    rw [sumF_app, sumF_prod, e2_ok n x l hv.2, e1_ok n x l hv.2, repG_ok n x f hv.1]

theorem e3_ok (n : Nat) (x : Nat -> Bool) : forall l : CGL, VGL n l -> (trip x (toAGL l)).2.2 = sumF n (e3R l) x
  | .nil, _ => rfl
  | .cons f l, hv => by
    show zadd (trip x (toAGL l)).2.2 (zmul (emb (evA x (toAG f))) (trip x (toAGL l)).2.1) =
      sumF n (e3R l ++ prodL (repG f) (e2R l)) x
    rw [sumF_app, sumF_prod, e3_ok n x l hv.2, e2_ok n x l hv.2, repG_ok n x f hv.1]

theorem ar2 (b s : Nat) : s * s + b * s <= (b + s) * (b + s) := by
  have e : (b + s) * (b + s) = s * s + b * s + (b * s + b * b) := by lib_nat
  rw [e]; exact Nat.le_add_right _ _

theorem ar3 (b s : Nat) : s * s * s + b * (s * s) <= (b + s) * (b + s) * (b + s) := by
  have e : (b + s) * (b + s) * (b + s) = s * s * s + b * (s * s) + (b * b * b + 3 * (b * b * s) + 2 * (b * s * s)) := by
    lib_nat
  rw [e]; exact Nat.le_add_right _ _

theorem len_e2 : forall l : CGL, (e2R l).length <= sBG l * sBG l
  | .nil => Nat.le_refl 0
  | .cons f l => by
    show (e2R l ++ prodL (repG f) (repGS l)).length <= (bndG f + sBG l) * (bndG f + sBG l)
    rw [len_app, len_prod]
    exact Nat.le_trans (Nat.add_le_add (len_e2 l) (Nat.mul_le_mul (repG_len f) (repGS_len l))) (ar2 _ _)

theorem len_e3 : forall l : CGL, (e3R l).length <= sBG l * sBG l * sBG l
  | .nil => Nat.le_refl 0
  | .cons f l => by
    show (e3R l ++ prodL (repG f) (e2R l)).length <= (bndG f + sBG l) * (bndG f + sBG l) * (bndG f + sBG l)
    rw [len_app, len_prod]
    exact Nat.le_trans (Nat.add_le_add (len_e3 l) (Nat.mul_le_mul (repG_len f) (len_e2 l))) (ar3 _ _)

/-- The character list of a MOD_9 gate. -/
def rep9 (l : CGL) : List (Prod Z3 (Nat -> Bool)) :=
  (a1, E) :: scale a2 (prodL ((a1, E) :: scale a2 (prodL (repGS l) (repGS l)))
    ((a1, E) :: scale a2 (prodL (e3R l) (e3R l))))

/-- **A MOD_9 gate over exact inputs is an exact sparse atom.** -/
theorem mod9_ok (n : Nat) (x : Nat -> Bool) (l : CGL) (hv : VGL n l) :
    emb (evA x (.modG 9 (toAGL l))) = sumF n (rep9 l) x := by
  rw [mod9_val]
  show zadd a1 (zmul a2 (zmul (zadd a1 (zmul a2 (zmul (trip x (toAGL l)).1 (trip x (toAGL l)).1)))
      (zadd a1 (zmul a2 (zmul (trip x (toAGL l)).2.2 (trip x (toAGL l)).2.2))))) = _
  rw [e1_ok n x l hv, e3_ok n x l hv]
  unfold rep9
  rw [Found.Pnp2475.sumF_one, sumF_scale, sumF_prod, Found.Pnp2475.sumF_one, Found.Pnp2475.sumF_one, sumF_scale,
    sumF_scale, sumF_prod, sumF_prod]

theorem len9 (l : CGL) : (rep9 l).length <=
    (sBG l * sBG l + 1) * (sBG l * sBG l * sBG l * (sBG l * sBG l * sBG l) + 1) + 1 := by
  unfold rep9
  show (scale a2 _).length + 1 <= _
  rw [len_scale, len_prod]
  show ((scale a2 _).length + 1) * ((scale a2 _).length + 1) + 1 <= _
  rw [len_scale, len_scale, len_prod, len_prod]
  exact Nat.succ_le_succ (Nat.mul_le_mul
    (Nat.succ_le_succ (Nat.mul_le_mul (repGS_len l) (repGS_len l)))
    (Nat.succ_le_succ (Nat.mul_le_mul (len_e3 l) (len_e3 l))))

/-- The MOD_9 gate as a Pnp2471 atom. -/
def atom9 (l : CGL) : CG := .atom (.modG 9 (toAGL l)) (rep9 l)

theorem atom9_ok (n : Nat) (l : CGL) (hv : VGL n l) : VG n (atom9 l) := fun x => mod9_ok n x l hv

end Found.Pnp2476

#print axioms Found.Pnp2476.step9
#print axioms Found.Pnp2476.tri9
#print axioms Found.Pnp2476.eq_of_beq9
#print axioms Found.Pnp2476.tri_wrap
#print axioms Found.Pnp2476.lt9
#print axioms Found.Pnp2476.cnt_lt
#print axioms Found.Pnp2476.upd0
#print axioms Found.Pnp2476.trip_inv
#print axioms Found.Pnp2476.fin9
#print axioms Found.Pnp2476.mod9_val
#print axioms Found.Pnp2476.e1_ok
#print axioms Found.Pnp2476.e2_ok
#print axioms Found.Pnp2476.e3_ok
#print axioms Found.Pnp2476.ar2
#print axioms Found.Pnp2476.ar3
#print axioms Found.Pnp2476.len_e2
#print axioms Found.Pnp2476.len_e3
#print axioms Found.Pnp2476.mod9_ok
#print axioms Found.Pnp2476.len9
#print axioms Found.Pnp2476.atom9_ok
