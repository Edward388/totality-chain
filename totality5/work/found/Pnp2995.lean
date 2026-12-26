/-
  T330 piece 2995. found/Pnp2995 -- cell 3, step C3-7 (s3, TL5j): the insertion step of window 4 on leaf lists.
  The leaf list of a full tree of depth k has length 2^k (len_lvP). Window 4's zeroT k has the leaf list zl k (2^k
  zeros, doubled k times; lv_zeroT), and incAt t q, which adds one at the leaf of the path q, is the pointwise sum with
  the indicator list indL q, built from the end of q by "indicator, then zeros" or "zeros, then indicator"
  (lv_incAt). So insL L k has the leaf list insLL L k, a fold over L (lv_insL).
    * zl, zerosOf, indL, insLL, pow_succ2, len_lvP, len_zl, len_zeros, len_ind, zip_zeros, lv_zeroT,
      lv_incAt, len_mask, lv_insL.
  CIC dependence: none.
-/
import found.Pnp2994
namespace Found.Pnp2995
set_option autoImplicit false
open Found.Pnp2989
open Found.Pnp2990
open LibAccZetaTree (BT Full zeta zeroT incAt insL maskOf)

/-- 2^k zeros. -/
def zl : Nat -> List Nat
  | 0 => [0]
  | k + 1 => zl k ++ zl k

/-- zeros of the same length. -/
def zerosOf : List Nat -> List Nat
  | [] => []
  | _ :: l => 0 :: zerosOf l

/-- the indicator list of a path, root first. -/
def indL : List Bool -> List Nat
  | [] => [1]
  | false :: q => indL q ++ zerosOf (indL q)
  | true :: q => zerosOf (indL q) ++ indL q

/-- the leaf list of insL. -/
def insLL : List (List Nat) -> Nat -> List Nat
  | [], k => zl k
  | ms :: L, k => zipS (insLL L k) (indL (maskOf ms k))

theorem pow_succ2 (k : Nat) : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
  show 2 ^ k * 2 = _
  show (2 ^ k * 0 + 2 ^ k) + 2 ^ k = _
  rw [Nat.mul_zero, Nat.zero_add]

theorem len_lvP : forall (k : Nat) (t : BT), Full k t -> (lv t).length = 2 ^ k
  | 0, .leaf _, _ => rfl
  | 0, .node _ _, h => nomatch h
  | _ + 1, .leaf _, h => nomatch h
  | k + 1, .node a b, h => by
    show (lv a ++ lv b).length = _
    rw [len_app, len_lvP k a h.1, len_lvP k b h.2, pow_succ2]

theorem len_zl : forall k : Nat, (zl k).length = 2 ^ k
  | 0 => rfl
  | k + 1 => by
    show (zl k ++ zl k).length = _
    rw [len_app, len_zl k, pow_succ2]

theorem len_zeros : forall l : List Nat, (zerosOf l).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_zeros l)

theorem len_ind : forall q : List Bool, (indL q).length = 2 ^ q.length
  | [] => rfl
  | false :: q => by
    show (indL q ++ zerosOf (indL q)).length = 2 ^ (q.length + 1)
    rw [len_app, len_zeros, len_ind q, pow_succ2]
  | true :: q => by
    show (zerosOf (indL q) ++ indL q).length = 2 ^ (q.length + 1)
    rw [len_app, len_zeros, len_ind q, pow_succ2]

theorem zip_zeros : forall (x y : List Nat), x.length = y.length -> zipS x (zerosOf y) = x
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | v :: x, _ :: y, h => by
    show (v + 0) :: zipS x (zerosOf y) = v :: x
    rw [zip_zeros x y (Nat.succ.inj h)]
    rfl

theorem lv_zeroT : forall k : Nat, lv (zeroT k) = zl k
  | 0 => rfl
  | k + 1 => by
    show lv (zeroT k) ++ lv (zeroT k) = zl k ++ zl k
    rw [lv_zeroT k]

/-- **adding one at a leaf is the sum with the indicator list.** -/
theorem lv_incAt : forall (k : Nat) (t : BT) (q : List Bool), Full k t -> q.length = k ->
    lv (incAt t q) = zipS (lv t) (indL q)
  | 0, .leaf _, [], _, _ => rfl
  | 0, .leaf _, _ :: _, _, h => Nat.noConfusion h
  | 0, .node _ _, _, h, _ => nomatch h
  | _ + 1, .leaf _, _, h, _ => nomatch h
  | _ + 1, .node _ _, [], _, h => Nat.noConfusion h
  | k + 1, .node a b, false :: q, h, hq => by
    have hq' : q.length = k := Nat.succ.inj hq
    show lv (incAt a q) ++ lv b = zipS (lv a ++ lv b) (indL q ++ zerosOf (indL q))
    have e1 : (lv a).length = (indL q).length := by rw [len_lvP k a h.1, len_ind, hq']
    have e2 : (lv b).length = (indL q).length := by rw [len_lvP k b h.2, len_ind, hq']
    rw [zip_app _ _ _ _ e1, zip_zeros _ _ e2, lv_incAt k a q h.1 hq']
  | k + 1, .node a b, true :: q, h, hq => by
    have hq' : q.length = k := Nat.succ.inj hq
    show lv a ++ lv (incAt b q) = zipS (lv a ++ lv b) (zerosOf (indL q) ++ indL q)
    have e1 : (lv a).length = (zerosOf (indL q)).length := by rw [len_lvP k a h.1, len_zeros, len_ind, hq']
    have e2 : (lv a).length = (indL q).length := by rw [len_lvP k a h.1, len_ind, hq']
    rw [zip_app _ _ _ _ e1, zip_zeros _ _ e2, lv_incAt k b q h.2 hq']

theorem len_mask (ms : List Nat) (k : Nat) : (maskOf ms k).length = k := by
  show (LibAccLayerC.varsFrom _ 0 k).length = k
  generalize 0 = i
  induction k generalizing i with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ (ih (i + 1))

/-- **the leaf list of insL.** -/
theorem lv_insL (k : Nat) : forall L : List (List Nat), lv (insL L k) = insLL L k
  | [] => lv_zeroT k
  | ms :: L => by
    show lv (incAt (insL L k) (maskOf ms k)) = zipS (insLL L k) (indL (maskOf ms k))
    rw [lv_incAt k _ _ (LibAccZetaTree.full_insL k L) (len_mask ms k), lv_insL k L]

end Found.Pnp2995

#print axioms Found.Pnp2995.pow_succ2
#print axioms Found.Pnp2995.len_lvP
#print axioms Found.Pnp2995.len_zl
#print axioms Found.Pnp2995.len_zeros
#print axioms Found.Pnp2995.len_ind
#print axioms Found.Pnp2995.zip_zeros
#print axioms Found.Pnp2995.lv_zeroT
#print axioms Found.Pnp2995.lv_incAt
#print axioms Found.Pnp2995.len_mask
#print axioms Found.Pnp2995.lv_insL
