/-
  T330 piece 2955. found/Pnp2955 -- cell 3, step C3-7 (s2e-1): one transducer for tr n (rs k a f) on codes.
  Window 4's decider uses tr n' (orRest k f) = OR over a of tr n' (rs k a f): every member is first restricted (rs k a,
  Pnp2943) and then capped (LibAccModelTr.tr n': variables i >= n read as variable n, MOD 0 read as OR). The
  transducer of Pnp2943 is extended to do both in one pass: after the k restricted variables, the remaining unary index
  is copied only up to n (state vc c, tvc), and a MOD gate whose unary modulus starts with a 0 is written as an OR
  (state af11). Then tx3 n k a .af (encA f r) = encA (tr n (rs k a f)) [] ++ tx3 n k a .afl r (tx3_af, mutual with
  tx3_afl), and on a whole code tx3 n k a .af (encA f []) = encA (tr n (rs k a f)) [] (tx3_rt).
    * St3, em3, nx3, tx3, tvc, tmd, rs_var, tr_cst, tvr, tvar, tx3_af, tx3_afl, tx3_rt.
  CIC dependence: none.
-/
import found.Pnp2943
namespace Found.Pnp2955
set_option autoImplicit false
open Found.Pnp815 (AF AFL)
open Found.Pnp821 (encA encAL)
open Found.Pnp760 (unA)
open Found.Pnp2943 (cc unA_app app_assoc'' succ_sub_succ' succ_add' app_nil'')

inductive St3 where
  | af : St3
  | af0 : St3
  | af1 : St3
  | af10 : St3
  | af11 : St3
  | mdc : St3
  | afl : St3
  | vr : Nat -> Nat -> St3
  | vc : Nat -> St3

section
variable (n k : Nat) (a : List Bool)

/-- the output on one bit. -/
def em3 : St3 -> Bool -> List Bool
  | .af, _ => []
  | .af0, false => (match k with | 0 => [false, false] | _ + 1 => [])
  | .af0, true => [false, true]
  | .af1, _ => []
  | .af10, false => [true, false, false]
  | .af10, true => [true, false, true]
  | .af11, false => [true, false, true]
  | .af11, true => [true, true, true]
  | .mdc, b => [b]
  | .afl, b => [b]
  | .vr _ 0, _ => []
  | .vr _ 1, true => [false, false]
  | .vr j 1, false => cc a j
  | .vr _ (_ + 2), true => []
  | .vr j (_ + 2), false => cc a j
  | .vc (_ + 1), true => [true]
  | .vc 0, true => []
  | .vc _, false => [false]

/-- the next state on one bit. -/
def nx3 : St3 -> Bool -> St3
  | .af, false => .af0
  | .af, true => .af1
  | .af0, false => (match k with | 0 => .vc n | m + 1 => .vr 0 (m + 1))
  | .af0, true => .af
  | .af1, false => .af10
  | .af1, true => .af11
  | .af10, _ => .afl
  | .af11, false => .afl
  | .af11, true => .mdc
  | .mdc, false => .afl
  | .mdc, true => .mdc
  | .afl, false => .afl
  | .afl, true => .af
  | .vr _ _, false => .afl
  | .vr _ 0, true => .vc n
  | .vr _ 1, true => .vc n
  | .vr j (m + 2), true => .vr (j + 1) (m + 1)
  | .vc (c + 1), true => .vc c
  | .vc 0, true => .vc 0
  | .vc _, false => .afl

/-- the transducer run. -/
def tx3 : St3 -> List Bool -> List Bool
  | _, [] => []
  | s, b :: l => em3 k a s b ++ tx3 (nx3 n k s b) l

/-- copying a unary index up to the cap c. -/
theorem tvc : forall (i c : Nat) (r : List Bool), tx3 n k a (.vc c) (unA i r) =
    (match Nat.blt i c with | true => unA i [] | false => unA c []) ++ tx3 n k a .afl r
  | 0, 0, _ => rfl
  | 0, _ + 1, _ => rfl
  | i + 1, 0, r => by
    show tx3 n k a (.vc 0) (unA i r) = _
    rw [tvc i 0 r]
    rfl
  | i + 1, c + 1, r => by
    show true :: tx3 n k a (.vc c) (unA i r) =
      (match Nat.blt i c with | true => unA (i + 1) [] | false => unA (c + 1) []) ++ tx3 n k a .afl r
    rw [tvc i c r]
    generalize Nat.blt i c = bb
    cases bb with
    | true => rfl
    | false => rfl

/-- copying the unary modulus of a MOD gate. -/
theorem tmd : forall (m : Nat) (r : List Bool), tx3 n k a .mdc (unA m r) = unA m [] ++ tx3 n k a .afl r
  | 0, _ => rfl
  | m + 1, r => by
    show true :: tx3 n k a .mdc (unA m r) = true :: (unA m [] ++ tx3 n k a .afl r)
    rw [tmd m r]

end

theorem rs_var (k : Nat) (a : List Bool) (i : Nat) : LibAccRestrict.rs (k + 1) a (.var i) =
    (match Nat.ble i k with | true => LibAccRestrict.cst (LibAccLayerC.nthB a i) | false => .var (i - (k + 1))) := rfl

theorem tr_cst (n : Nat) (b : Bool) : LibAccModelTr.tr n (LibAccRestrict.cst b) = LibAccRestrict.cst b := by
  cases b with
  | true => rfl
  | false => rfl

section
variable (n k : Nat) (a : List Bool)

/-- the counting phase below the threshold, then the capped copy. -/
theorem tvr : forall (i j m : Nat) (r : List Bool), tx3 n k a (.vr j (m + 1)) (unA i r) =
    (match Nat.ble i m with
     | true => cc a (j + i)
     | false => false :: false :: (match Nat.blt (i - (m + 1)) n with
        | true => unA (i - (m + 1)) [] | false => unA n [])) ++ tx3 n k a .afl r
  | 0, _, 0, _ => rfl
  | 0, _, _ + 1, _ => rfl
  | i + 1, j, 0, r => by
    show false :: false :: tx3 n k a (.vc n) (unA i r) = _
    rw [tvc n k a i n r]
    rfl
  | i + 1, j, m + 1, r => by
    show tx3 n k a (.vr (j + 1) (m + 1)) (unA i r) = _
    rw [tvr i (j + 1) m r, succ_add' j i, <- succ_sub_succ' i (m + 1)]
    rfl

/-- a variable leaf. -/
theorem tvar (i : Nat) (r : List Bool) :
    tx3 n k a .af (encA (.var i) r) = encA (LibAccModelTr.tr n (LibAccRestrict.rs k a (.var i))) [] ++ tx3 n k a .afl r := by
  cases k with
  | zero =>
    show false :: false :: tx3 n 0 a (.vc n) (unA i r) =
      encA (match Nat.blt i n with | true => .var i | false => .var n) [] ++ tx3 n 0 a .afl r
    rw [tvc n 0 a i n r]
    generalize Nat.blt i n = bb
    cases bb with
    | true => rfl
    | false => rfl
  | succ m =>
    show tx3 n (m + 1) a (.vr 0 (m + 1)) (unA i r) = _
    rw [tvr n (m + 1) a i 0 m r, Nat.zero_add, rs_var m a i]
    cases Nat.ble i m with
    | true =>
      rw [tr_cst]
      rfl
    | false =>
      show _ = encA (match Nat.blt (i - (m + 1)) n with | true => .var (i - (m + 1)) | false => .var n) [] ++ _
      generalize Nat.blt (i - (m + 1)) n = bb
      cases bb with
      | true => rfl
      | false => rfl

mutual
theorem tx3_af : forall (f : AF) (r : List Bool),
    tx3 n k a .af (encA f r) = encA (LibAccModelTr.tr n (LibAccRestrict.rs k a f)) [] ++ tx3 n k a .afl r
  | .var i, r => tvar n k a i r
  | .neg f, r => by
    show false :: true :: tx3 n k a .af (encA f r) = _
    rw [tx3_af f r]
    rfl
  | .andG l, r => by
    show true :: false :: false :: tx3 n k a .afl (encAL l r) = _
    rw [tx3_afl l r]
    rfl
  | .orG l, r => by
    show true :: false :: true :: tx3 n k a .afl (encAL l r) = _
    rw [tx3_afl l r]
    rfl
  | .modG 0 l, r => by
    show true :: false :: true :: tx3 n k a .afl (encAL l r) = _
    rw [tx3_afl l r]
    rfl
  | .modG (m + 1) l, r => by
    show true :: true :: true :: tx3 n k a .mdc (unA m (encAL l r)) = _
    rw [tmd n k a m (encAL l r), tx3_afl l r, unA_app m [] _]
    show true :: true :: true :: unA m (encAL (LibAccModelTr.trL n (LibAccRestrict.rsL k a l)) [] ++ tx3 n k a .afl r) =
      true :: true :: true :: (unA m (encAL (LibAccModelTr.trL n (LibAccRestrict.rsL k a l)) []) ++ tx3 n k a .afl r)
    rw [unA_app m (encAL (LibAccModelTr.trL n (LibAccRestrict.rsL k a l)) []) (tx3 n k a .afl r)]
theorem tx3_afl : forall (l : AFL) (r : List Bool),
    tx3 n k a .afl (encAL l r) = encAL (LibAccModelTr.trL n (LibAccRestrict.rsL k a l)) [] ++ tx3 n k a .afl r
  | .nil, _ => rfl
  | .cons f l, r => by
    show true :: tx3 n k a .af (encA f (encAL l r)) = _
    rw [tx3_af f (encAL l r), tx3_afl l r]
    show true :: (encA (LibAccModelTr.tr n (LibAccRestrict.rs k a f)) [] ++
        (encAL (LibAccModelTr.trL n (LibAccRestrict.rsL k a l)) [] ++ tx3 n k a .afl r)) =
      true :: encA (LibAccModelTr.tr n (LibAccRestrict.rs k a f)) (encAL (LibAccModelTr.trL n (LibAccRestrict.rsL k a l)) []) ++
        tx3 n k a .afl r
    rw [Found.Pnp2299.encA_app (LibAccModelTr.tr n (LibAccRestrict.rs k a f)) (encAL (LibAccModelTr.trL n (LibAccRestrict.rsL k a l)) [])]
    exact (congrArg (List.cons true) (app_assoc'' _ _ _)).symm
end

/-- **The transducer computes the capped restriction on codes.** -/
theorem tx3_rt (f : AF) : tx3 n k a .af (encA f []) = encA (LibAccModelTr.tr n (LibAccRestrict.rs k a f)) [] :=
  (tx3_af n k a f []).trans (app_nil'' _)

end

end Found.Pnp2955

#print axioms Found.Pnp2955.tvc
#print axioms Found.Pnp2955.tmd
#print axioms Found.Pnp2955.rs_var
#print axioms Found.Pnp2955.tr_cst
#print axioms Found.Pnp2955.tvr
#print axioms Found.Pnp2955.tvar
#print axioms Found.Pnp2955.tx3_af
#print axioms Found.Pnp2955.tx3_afl
#print axioms Found.Pnp2955.tx3_rt
