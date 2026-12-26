/-
  T330 piece 2943. found/Pnp2943 -- cell 3, step C3-7 (s2b): the restriction rs on formula codes as a one-pass
  transducer. The code of a formula (Pnp821.encA) is read bit by bit with a finite control St and a counter: the
  control knows whether a formula tag (af, af0, af1, af10) or a list tag (afl) comes next, copies the unary modulus
  of a MOD gate (md), and on a variable tag counts the unary index in state vr j m (j ones read, m more before the
  threshold k). An index i < k is replaced by the code of the constant cst (nthB a i), an index i >= k is written as
  the variable i - k. Every bit gives a fixed output (em) and a next state (nx); tx runs this over a list. Then
  tx af (encA f r) = encA (rs k a f) [] ++ tx afl r (tx_af), and likewise for lists (tx_afl), so
  tx af (encA f []) = encA (rs k a f) [] (tx_rs). After this the transducer is one loop of a fixed step, which the
  next piece makes CompF.
    * St, cc, em, nx, tx, tx_cons, unA_app, app_assoc'', succ_sub_succ', succ_add', app_nil'', tx_md, tx_v0, tx_vr, tx_var, tx_af, tx_afl, tx_rs.
  CIC dependence: none.
-/
import found.Pnp821
import found.Pnp2299
import lib.acc.AccRestrict
namespace Found.Pnp2943
set_option autoImplicit false
open Found.Pnp815 (AF AFL)
open Found.Pnp821 (encA encAL)
open Found.Pnp760 (unA)

inductive St where
  | af : St
  | af0 : St
  | af1 : St
  | af10 : St
  | afl : St
  | md : St
  | vr : Nat -> Nat -> St

section
variable (k : Nat) (a : List Bool)

/-- the code of the constant for index j. -/
def cc (j : Nat) : List Bool := encA (LibAccRestrict.cst (LibAccLayerC.nthB a j)) []

/-- the output on one bit. -/
def em : St -> Bool -> List Bool
  | .af, _ => []
  | .af0, false => (match k with | 0 => [false, false] | _ + 1 => [])
  | .af0, true => [false, true]
  | .af1, false => []
  | .af1, true => [true, true]
  | .af10, false => [true, false, false]
  | .af10, true => [true, false, true]
  | .afl, b => [b]
  | .md, b => [b]
  | .vr _ 0, b => [b]
  | .vr _ 1, true => [false, false]
  | .vr j 1, false => cc a j
  | .vr _ (_ + 2), true => []
  | .vr j (_ + 2), false => cc a j

/-- the next state on one bit. -/
def nx : St -> Bool -> St
  | .af, false => .af0
  | .af, true => .af1
  | .af0, false => .vr 0 k
  | .af0, true => .af
  | .af1, false => .af10
  | .af1, true => .md
  | .af10, _ => .afl
  | .afl, false => .afl
  | .afl, true => .af
  | .md, false => .afl
  | .md, true => .md
  | .vr _ _, false => .afl
  | .vr j 0, true => .vr (j + 1) 0
  | .vr j (m + 1), true => .vr (j + 1) m

/-- the transducer run. -/
def tx : St -> List Bool -> List Bool
  | _, [] => []
  | s, b :: l => em k a s b ++ tx (nx k s b) l

theorem tx_cons (s : St) (b : Bool) (l : List Bool) : tx k a s (b :: l) = em k a s b ++ tx k a (nx k s b) l := rfl

end

theorem unA_app : forall (m : Nat) (X Y : List Bool), unA m X ++ Y = unA m (X ++ Y)
  | 0, _, _ => rfl
  | m + 1, X, Y => by
    show true :: (unA m X ++ Y) = true :: unA m (X ++ Y)
    rw [unA_app m X Y]

section
variable (k : Nat) (a : List Bool)

theorem tx_md : forall (m : Nat) (r : List Bool), tx k a .md (unA m r) = unA m [] ++ tx k a .afl r
  | 0, _ => rfl
  | m + 1, r => by
    show true :: tx k a .md (unA m r) = true :: (unA m [] ++ tx k a .afl r)
    rw [tx_md m r]

theorem tx_v0 : forall (i j : Nat) (r : List Bool), tx k a (.vr j 0) (unA i r) = unA i [] ++ tx k a .afl r
  | 0, _, _ => rfl
  | i + 1, j, r => by
    show true :: tx k a (.vr (j + 1) 0) (unA i r) = true :: (unA i [] ++ tx k a .afl r)
    rw [tx_v0 i (j + 1) r]

theorem app_assoc'' : forall (X Y Z : List Bool), (X ++ Y) ++ Z = X ++ (Y ++ Z)
  | [], _, _ => rfl
  | b :: X, Y, Z => congrArg (List.cons b) (app_assoc'' X Y Z)

theorem succ_sub_succ' (i : Nat) : forall m : Nat, (i + 1) - (m + 1) = i - m
  | 0 => rfl
  | m + 1 => by
    show Nat.pred ((i + 1) - (m + 1)) = Nat.pred (i - m)
    rw [succ_sub_succ' i m]

theorem succ_add' (j i : Nat) : j + 1 + i = j + (i + 1) := by
  rw [Nat.add_assoc, Nat.add_comm 1 i]

/-- the counting phase with m + 1 ones still below the threshold. -/
theorem tx_vr : forall (i j m : Nat) (r : List Bool), tx k a (.vr j (m + 1)) (unA i r) =
    (match Nat.ble i m with
     | true => cc a (j + i)
     | false => false :: false :: unA (i - (m + 1)) []) ++ tx k a .afl r
  | 0, j, 0, r => rfl
  | 0, j, _ + 1, r => rfl
  | i + 1, j, 0, r => by
    show false :: false :: tx k a (.vr (j + 1) 0) (unA i r) = (false :: false :: unA i []) ++ tx k a .afl r
    rw [tx_v0 k a i (j + 1) r]
    rfl
  | i + 1, j, m + 1, r => by
    show tx k a (.vr (j + 1) (m + 1)) (unA i r) = _
    rw [tx_vr i (j + 1) m r, succ_add' j i, <- succ_sub_succ' i (m + 1)]
    rfl

/-- a variable leaf. -/
theorem tx_var (i : Nat) (r : List Bool) :
    tx k a .af (encA (.var i) r) = encA (LibAccRestrict.rs k a (.var i)) [] ++ tx k a .afl r := by
  cases k with
  | zero =>
    show false :: false :: tx 0 a (.vr 0 0) (unA i r) = _
    rw [tx_v0 0 a i 0 r]
    rfl
  | succ m =>
    show tx (m + 1) a (.vr 0 (m + 1)) (unA i r) = _
    rw [tx_vr (m + 1) a i 0 m r, Nat.zero_add]
    show _ = encA (match Nat.ble i m with
      | true => LibAccRestrict.cst (LibAccLayerC.nthB a i)
      | false => .var (i - (m + 1))) [] ++ tx (m + 1) a .afl r
    cases Nat.ble i m with
    | true => rfl
    | false => rfl

mutual
theorem tx_af : forall (f : AF) (r : List Bool),
    tx k a .af (encA f r) = encA (LibAccRestrict.rs k a f) [] ++ tx k a .afl r
  | .var i, r => tx_var k a i r
  | .neg f, r => by
    show false :: true :: tx k a .af (encA f r) = _
    rw [tx_af f r]
    rfl
  | .andG l, r => by
    show true :: false :: false :: tx k a .afl (encAL l r) = _
    rw [tx_afl l r]
    rfl
  | .orG l, r => by
    show true :: false :: true :: tx k a .afl (encAL l r) = _
    rw [tx_afl l r]
    rfl
  | .modG m l, r => by
    show true :: true :: tx k a .md (unA m (encAL l r)) = _
    rw [tx_md k a m (encAL l r), tx_afl l r, unA_app m [] _]
    show true :: true :: unA m (encAL (LibAccRestrict.rsL k a l) [] ++ tx k a .afl r) =
      true :: true :: (unA m (encAL (LibAccRestrict.rsL k a l) []) ++ tx k a .afl r)
    rw [unA_app m (encAL (LibAccRestrict.rsL k a l) []) (tx k a .afl r)]
theorem tx_afl : forall (l : AFL) (r : List Bool),
    tx k a .afl (encAL l r) = encAL (LibAccRestrict.rsL k a l) [] ++ tx k a .afl r
  | .nil, _ => rfl
  | .cons f l, r => by
    show true :: tx k a .af (encA f (encAL l r)) = _
    rw [tx_af f (encAL l r), tx_afl l r]
    show true :: (encA (LibAccRestrict.rs k a f) [] ++ (encAL (LibAccRestrict.rsL k a l) [] ++ tx k a .afl r)) =
      true :: encA (LibAccRestrict.rs k a f) (encAL (LibAccRestrict.rsL k a l) []) ++ tx k a .afl r
    rw [Found.Pnp2299.encA_app (LibAccRestrict.rs k a f) (encAL (LibAccRestrict.rsL k a l) [])]
    exact (congrArg (List.cons true) (app_assoc'' _ _ _)).symm
end

theorem app_nil'' : forall X : List Bool, X ++ [] = X
  | [] => rfl
  | b :: X => congrArg (List.cons b) (app_nil'' X)

/-- **The transducer computes the restriction on codes.** -/
theorem tx_rs (k : Nat) (a : List Bool) (f : AF) : tx k a .af (encA f []) = encA (LibAccRestrict.rs k a f) [] :=
  (tx_af k a f []).trans (app_nil'' _)

end

end Found.Pnp2943

#print axioms Found.Pnp2943.tx_cons
#print axioms Found.Pnp2943.unA_app
#print axioms Found.Pnp2943.tx_md
#print axioms Found.Pnp2943.tx_v0
#print axioms Found.Pnp2943.app_assoc''
#print axioms Found.Pnp2943.succ_sub_succ'
#print axioms Found.Pnp2943.succ_add'
#print axioms Found.Pnp2943.tx_vr
#print axioms Found.Pnp2943.tx_var
#print axioms Found.Pnp2943.tx_af
#print axioms Found.Pnp2943.tx_afl
#print axioms Found.Pnp2943.app_nil''
#print axioms Found.Pnp2943.tx_rs
