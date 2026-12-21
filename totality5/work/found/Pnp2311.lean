/-
  T330 piece 2311. found/Pnp2311 -- Batcher's odd-even merge sort as a comparator network, and that it keeps counts
  (cell 3, (S1') (ii)).

  mn and mx are a comparator. evn and odd split a list into its even and odd positions. cmp O E interleaves two lists
  through comparators, and mrg k A B is Batcher's odd-even merge of two lists of length 2^k: merge the even parts,
  merge the odd parts, then pass the interleaving through one layer of comparators. srtB k l sorts a list of length
  2^k by merging the sorted halves. Every comparator keeps the pair it is given (as counts), so mrg and srtB keep the
  counts of their input (cnt_mrg, cnt_srtB) whatever the lengths are; this is the soundness half of the permutation
  check. (That srtB sorts -- the completeness half, by the 0-1 principle -- comes next.)
    * mn, mx, cnt_mnmx, cnt_app, evn, odd, cnt_eo, cmp, cnt_cmp, mrg, cnt_mrg, takeN, dropN, cnt_td, srtB, cnt_srtB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2310

namespace Found.Pnp2311

set_option autoImplicit false

open Found.Pnp2300 (beq_eq)
open Found.Pnp2310 (ltb cnt)

def mn (a b : Nat) : Nat := match ltb b a with | true => b | false => a
def mx (a b : Nat) : Nat := match ltb b a with | true => a | false => b

def ind (x a : Nat) : Nat := match Nat.beq x a with | true => 1 | false => 0

theorem cnt_mnmx (x a b : Nat) : ind x (mn a b) + ind x (mx a b) = ind x a + ind x b := by
  show ind x (match ltb b a with | true => b | false => a) + ind x (match ltb b a with | true => a | false => b) = _
  cases ltb b a with
  | true => exact Nat.add_comm _ _
  | false => rfl

theorem cnt_app (x : Nat) : forall (l1 l2 : List Nat), cnt x (l1 ++ l2) = cnt x l1 + cnt x l2
  | [], l2 => (Nat.zero_add _).symm
  | a :: l1, l2 => by
    show ind x a + cnt x (l1 ++ l2) = (ind x a + cnt x l1) + cnt x l2
    rw [cnt_app x l1 l2, Nat.add_assoc]

def evn : List Nat -> List Nat
  | [] => []
  | [a] => [a]
  | a :: _ :: l => a :: evn l

def odd : List Nat -> List Nat
  | [] => []
  | [_] => []
  | _ :: b :: l => b :: odd l

theorem add4 (a b c d : Nat) : (a + c) + (b + d) = (a + b) + (c + d) := by
  rw [Nat.add_assoc, Nat.add_assoc, <- Nat.add_assoc c b d, Nat.add_comm c b, Nat.add_assoc b c d]

theorem cnt_eo (x : Nat) : forall l : List Nat, cnt x (evn l) + cnt x (odd l) = cnt x l
  | [] => rfl
  | [a] => rfl
  | a :: b :: l => by
    show (ind x a + cnt x (evn l)) + (ind x b + cnt x (odd l)) = ind x a + (ind x b + cnt x l)
    rw [add4, cnt_eo x l, Nat.add_assoc]

/-- Interleave O and E through a layer of comparators. -/
def cmp : List Nat -> List Nat -> List Nat
  | [], e => e
  | o :: os, [] => o :: os
  | o :: os, e :: es => mn o e :: mx o e :: cmp os es

theorem cnt_cmp (x : Nat) : forall (o e : List Nat), cnt x (cmp o e) = cnt x o + cnt x e
  | [], e => (Nat.zero_add _).symm
  | o :: os, [] => rfl
  | o :: os, e :: es => by
    show ind x (mn o e) + (ind x (mx o e) + cnt x (cmp os es)) = (ind x o + cnt x os) + (ind x e + cnt x es)
    rw [cnt_cmp x os es, <- Nat.add_assoc, cnt_mnmx, add4]

/-- Batcher's odd-even merge. -/
def mrg : Nat -> List Nat -> List Nat -> List Nat
  | 0, [], b => b
  | 0, [a], [] => [a]
  | 0, [a], [b] => [mn a b, mx a b]
  | 0, [a], b1 :: b2 :: bs => a :: b1 :: b2 :: bs
  | 0, a1 :: a2 :: as, b => a1 :: a2 :: (as ++ b)
  | k + 1, a, b => match mrg k (evn a) (evn b) with
    | [] => mrg k (odd a) (odd b)
    | e :: es => e :: cmp (mrg k (odd a) (odd b)) es

theorem cnt_mrg (x : Nat) : forall (k : Nat) (a b : List Nat), cnt x (mrg k a b) = cnt x a + cnt x b
  | 0, [], b => (Nat.zero_add _).symm
  | 0, [a], [] => rfl
  | 0, [a], [b] => by
    show ind x (mn a b) + (ind x (mx a b) + 0) = (ind x a + 0) + (ind x b + 0)
    rw [Nat.add_zero, Nat.add_zero, Nat.add_zero, cnt_mnmx]
  | 0, [a], b1 :: b2 :: bs => cnt_app x [a] (b1 :: b2 :: bs)
  | 0, a1 :: a2 :: as, b => cnt_app x (a1 :: a2 :: as) b
  | k + 1, a, b => by
    have hE := cnt_mrg x k (evn a) (evn b)
    have hO := cnt_mrg x k (odd a) (odd b)
    have goal : cnt x (mrg k (evn a) (evn b)) + cnt x (mrg k (odd a) (odd b)) = cnt x a + cnt x b := by
      rw [hE, hO, add4, cnt_eo, cnt_eo]
    show cnt x (match mrg k (evn a) (evn b) with
      | [] => mrg k (odd a) (odd b)
      | e :: es => e :: cmp (mrg k (odd a) (odd b)) es) = _
    revert goal
    cases mrg k (evn a) (evn b) with
    | nil => intro g; rw [<- g]; exact (Nat.zero_add _).symm
    | cons e es =>
      intro g
      rw [<- g]
      show ind x e + cnt x (cmp (mrg k (odd a) (odd b)) es) = (ind x e + cnt x es) + cnt x (mrg k (odd a) (odd b))
      rw [cnt_cmp, Nat.add_assoc, Nat.add_comm (cnt x (mrg k (odd a) (odd b)))]

def takeN : Nat -> List Nat -> List Nat
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, a :: l => a :: takeN n l

def dropN : Nat -> List Nat -> List Nat
  | 0, l => l
  | _ + 1, [] => []
  | n + 1, _ :: l => dropN n l

theorem cnt_td (x : Nat) : forall (n : Nat) (l : List Nat), cnt x (takeN n l) + cnt x (dropN n l) = cnt x l
  | 0, l => Nat.zero_add _
  | _ + 1, [] => rfl
  | n + 1, a :: l => by
    show (ind x a + cnt x (takeN n l)) + cnt x (dropN n l) = ind x a + cnt x l
    rw [Nat.add_assoc, cnt_td x n l]

/-- Batcher's odd-even merge sort of a list of length 2^k. -/
def srtB : Nat -> List Nat -> List Nat
  | 0, l => l
  | k + 1, l => mrg k (srtB k (takeN (2 ^ k) l)) (srtB k (dropN (2 ^ k) l))

theorem cnt_srtB (x : Nat) : forall (k : Nat) (l : List Nat), cnt x (srtB k l) = cnt x l
  | 0, _ => rfl
  | k + 1, l => by
    show cnt x (mrg k (srtB k (takeN (2 ^ k) l)) (srtB k (dropN (2 ^ k) l))) = cnt x l
    rw [cnt_mrg, cnt_srtB x k, cnt_srtB x k, cnt_td]

end Found.Pnp2311
#print axioms Found.Pnp2311.mn
#print axioms Found.Pnp2311.mx
#print axioms Found.Pnp2311.ind
#print axioms Found.Pnp2311.cnt_mnmx
#print axioms Found.Pnp2311.cnt_app
#print axioms Found.Pnp2311.evn
#print axioms Found.Pnp2311.odd
#print axioms Found.Pnp2311.add4
#print axioms Found.Pnp2311.cnt_eo
#print axioms Found.Pnp2311.cmp
#print axioms Found.Pnp2311.cnt_cmp
#print axioms Found.Pnp2311.mrg
#print axioms Found.Pnp2311.cnt_mrg
#print axioms Found.Pnp2311.takeN
#print axioms Found.Pnp2311.dropN
#print axioms Found.Pnp2311.cnt_td
#print axioms Found.Pnp2311.srtB
#print axioms Found.Pnp2311.cnt_srtB
