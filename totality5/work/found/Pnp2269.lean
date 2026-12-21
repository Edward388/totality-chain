/-
  T330 piece 2269. found/Pnp2269 -- the bit strings of length n in order, and an f-bit code of every field
  element.

  nthL l k is the k-th entry of a list of bit strings. allBits n lists all bit strings of length n so that
  the k-th one has value k (val_nth, for k < 2^n) and every string of length n sits at the position given by
  its value (nth_val). idxE finds the position of an element in the element list by the equality test; for
  a member it is a position holding that element (nth_idx) below the length (idx_lt). The code encE a of an
  element is the bit string at that position; when the list has exactly 2^f entries, decoding the code
  gives the element back (dec_enc) and the code has f bits (len_enc).
    * nthL, len_mapC, len_allB, nthL_app_l, nthL_app_r, nthL_mapC, val_nth, len_nth, nth_val, idxE, nth_idx,
      idx_lt, encE, dec_enc, len_enc.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2268

namespace Found.Pnp2269

set_option autoImplicit false

open DetChain
open Found.Pnp8 (allBits mapC)
open Found.Pnp2252 (eqR eqR_t)
open Found.Pnp2260 (valF nthD decP)
open Found.Pnp237 (Mem)

def nthL : List (List Bool) -> Nat -> List Bool
  | [], _ => []
  | a :: _, 0 => a
  | _ :: l, i + 1 => nthL l i

theorem len_mapC (b : Bool) : forall A : List (List Bool), (mapC b A).length = A.length
  | [] => rfl
  | _ :: A => congrArg Nat.succ (len_mapC b A)

theorem len_app' {X : Type} : forall l1 l2 : List X, (l1 ++ l2).length = l1.length + l2.length
  | [], l2 => (Nat.zero_add _).symm
  | _ :: l1, l2 => by
    show (l1 ++ l2).length + 1 = (l1.length + 1) + l2.length
    rw [len_app' l1 l2, Nat.add_right_comm]

theorem len_allB : forall n : Nat, (allBits n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    show (mapC false (allBits n) ++ mapC true (allBits n)).length = 2 ^ n * 2
    rw [len_app', len_mapC, len_mapC, len_allB n, Nat.mul_two]

theorem nthL_app_l : forall (A B : List (List Bool)) (k : Nat), k < A.length -> nthL (A ++ B) k = nthL A k
  | [], _, _, h => nomatch h
  | _ :: _, _, 0, _ => rfl
  | _ :: A, B, k + 1, h => nthL_app_l A B k (Nat.lt_of_succ_lt_succ h)

theorem nthL_app_r : forall (A B : List (List Bool)) (j : Nat), nthL (A ++ B) (A.length + j) = nthL B j
  | [], B, j => by
    show nthL B (0 + j) = nthL B j
    rw [Nat.zero_add]
  | x :: A, B, j => by
    show nthL (x :: (A ++ B)) ((A.length + 1) + j) = nthL B j
    rw [Nat.add_right_comm]
    exact nthL_app_r A B j

theorem nthL_mapC (b : Bool) : forall (A : List (List Bool)) (k : Nat), k < A.length -> nthL (mapC b A) k = b :: nthL A k
  | [], _, h => nomatch h
  | _ :: _, 0, _ => rfl
  | _ :: A, k + 1, h => nthL_mapC b A k (Nat.lt_of_succ_lt_succ h)

theorem len_nth : forall (n k : Nat), k < 2 ^ n -> (nthL (allBits n) k).length = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => nomatch Nat.lt_of_succ_lt_succ h
  | n + 1, k, h => by
    cases Nat.lt_or_ge k (2 ^ n) with
    | inl hk =>
      show (nthL (mapC false (allBits n) ++ mapC true (allBits n)) k).length = n + 1
      rw [nthL_app_l _ _ k (by rw [len_mapC, len_allB]; exact hk), nthL_mapC false _ k (by rw [len_allB]; exact hk)]
      exact congrArg Nat.succ (len_nth n k hk)
    | inr hk =>
      cases Nat.le.dest hk with
      | intro j hj =>
        have hj2 : j < 2 ^ n := by
          have h' : 2 ^ n + j < 2 ^ n + 2 ^ n := by rw [hj, <- Nat.mul_two]; exact h
          exact Nat.lt_of_add_lt_add_left h'
        rw [<- hj]
        show (nthL (mapC false (allBits n) ++ mapC true (allBits n)) (2 ^ n + j)).length = n + 1
        have e : 2 ^ n = (mapC false (allBits n)).length := by rw [len_mapC, len_allB]
        rw [e, nthL_app_r, nthL_mapC true _ j (by rw [len_allB]; exact hj2)]
        exact congrArg Nat.succ (len_nth n j hj2)

theorem val_nth : forall (n k : Nat), k < 2 ^ n -> valF (nthL (allBits n) k) = k
  | 0, 0, _ => rfl
  | 0, _ + 1, h => nomatch Nat.lt_of_succ_lt_succ h
  | n + 1, k, h => by
    cases Nat.lt_or_ge k (2 ^ n) with
    | inl hk =>
      show valF (nthL (mapC false (allBits n) ++ mapC true (allBits n)) k) = k
      rw [nthL_app_l _ _ k (by rw [len_mapC, len_allB]; exact hk), nthL_mapC false _ k (by rw [len_allB]; exact hk)]
      show 0 + valF (nthL (allBits n) k) = k
      rw [val_nth n k hk, Nat.zero_add]
    | inr hk =>
      cases Nat.le.dest hk with
      | intro j hj =>
        have hj2 : j < 2 ^ n := by
          have h' : 2 ^ n + j < 2 ^ n + 2 ^ n := by rw [hj, <- Nat.mul_two]; exact h
          exact Nat.lt_of_add_lt_add_left h'
        rw [<- hj]
        show valF (nthL (mapC false (allBits n) ++ mapC true (allBits n)) (2 ^ n + j)) = 2 ^ n + j
        have e : 2 ^ n = (mapC false (allBits n)).length := by rw [len_mapC, len_allB]
        have e2 : valF (nthL (mapC true (allBits n)) j) = 2 ^ n + j := by
          rw [nthL_mapC true _ j (by rw [len_allB]; exact hj2)]
          show 2 ^ (nthL (allBits n) j).length + valF (nthL (allBits n) j) = 2 ^ n + j
          rw [len_nth n j hj2, val_nth n j hj2]
        rw [e, nthL_app_r]
        rw [<- e]
        exact e2

theorem val_lt : forall u : List Bool, valF u < 2 ^ u.length
  | [] => Nat.lt_succ_self 0
  | b :: u => by
    have h := val_lt u
    cases b with
    | false =>
      show 0 + valF u < 2 ^ u.length * 2
      rw [Nat.zero_add, Nat.mul_two]
      exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
    | true =>
      show 2 ^ u.length + valF u < 2 ^ u.length * 2
      rw [Nat.mul_two]
      exact Nat.add_lt_add_left h _

theorem nth_val : forall u : List Bool, nthL (allBits u.length) (valF u) = u
  | [] => rfl
  | b :: u => by
    have hv := val_lt u
    cases b with
    | false =>
      show nthL (mapC false (allBits u.length) ++ mapC true (allBits u.length)) (0 + valF u) = false :: u
      rw [Nat.zero_add, nthL_app_l _ _ _ (by rw [len_mapC, len_allB]; exact hv),
        nthL_mapC false _ _ (by rw [len_allB]; exact hv), nth_val u]
    | true =>
      show nthL (mapC false (allBits u.length) ++ mapC true (allBits u.length)) (2 ^ u.length + valF u) = true :: u
      have e : 2 ^ u.length = (mapC false (allBits u.length)).length := by rw [len_mapC, len_allB]
      rw [e, nthL_app_r, nthL_mapC true _ _ (by rw [len_allB]; exact hv), nth_val u]

variable {R : Type} (K : CRing R)

/-- The first position of an element in a list, by the equality test. -/
def idxE (deq : R -> Bool) (a : R) : List R -> Nat
  | [] => 0
  | b :: l => match eqR K deq a b with
    | true => 0
    | false => idxE deq a l + 1

theorem nth_idx (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (d a : R) :
    forall l : List R, Mem a l -> nthD d l (idxE K deq a l) = a /\ idxE K deq a l < l.length
  | [], h => nomatch h
  | b :: l, h => by
    show nthD d (b :: l) (match eqR K deq a b with | true => 0 | false => idxE K deq a l + 1) = a /\
      (match eqR K deq a b with | true => 0 | false => idxE K deq a l + 1) < l.length + 1
    cases he : eqR K deq a b with
    | true => exact And.intro (eqR_t K deq hdeq a b he).symm (Nat.zero_lt_succ _)
    | false =>
      have hm : Mem a l := by
        cases h with
        | inl e =>
          rw [e] at he
          have t : eqR K deq b b = true := (hdeq _).2 (K.add_neg b)
          rw [he] at t
          cases t
        | inr t => exact t
      have ih := nth_idx deq hdeq d a l hm
      exact And.intro ih.1 (Nat.succ_lt_succ ih.2)

/-- The f-bit code of an element: the bit string at its position. -/
def encE (deq : R -> Bool) (f : Nat) (els : List R) (a : R) : List Bool := nthL (allBits f) (idxE K deq a els)

theorem dec_enc (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (d : R) (els : List R) (f : Nat)
    (hl : els.length = 2 ^ f) (a : R) (ha : Mem a els) : decP d els (encE K deq f els a) = a := by
  have h := nth_idx K deq hdeq d a els ha
  show nthD d els (valF (nthL (allBits f) (idxE K deq a els))) = a
  rw [val_nth f _ (by rw [<- hl]; exact h.2)]
  exact h.1

theorem len_enc (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (d : R) (els : List R) (f : Nat)
    (hl : els.length = 2 ^ f) (a : R) (ha : Mem a els) : (encE K deq f els a).length = f :=
  len_nth f _ (by rw [<- hl]; exact (nth_idx K deq hdeq d a els ha).2)

end Found.Pnp2269

#print axioms Found.Pnp2269.nthL
#print axioms Found.Pnp2269.len_mapC
#print axioms Found.Pnp2269.len_app'
#print axioms Found.Pnp2269.len_allB
#print axioms Found.Pnp2269.nthL_app_l
#print axioms Found.Pnp2269.nthL_app_r
#print axioms Found.Pnp2269.nthL_mapC
#print axioms Found.Pnp2269.len_nth
#print axioms Found.Pnp2269.val_nth
#print axioms Found.Pnp2269.val_lt
#print axioms Found.Pnp2269.nth_val
#print axioms Found.Pnp2269.idxE
#print axioms Found.Pnp2269.nth_idx
#print axioms Found.Pnp2269.encE
#print axioms Found.Pnp2269.dec_enc
#print axioms Found.Pnp2269.len_enc
