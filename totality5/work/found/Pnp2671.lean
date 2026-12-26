/-
  T330 piece 2671. found/Pnp2671 -- H67 path (i), piece K6d-13f: the counter's question is an existential question
  over l blocks of length L.
  The counter of Pnp2658/2663 asks hitZ m (l L + 1) (dumL C l L) z: does some string of the list hash to the target?
  The list is the tagged l-fold product of C plus one dummy string. If every code of C has length L and a Boolean test
  p accepts exactly the codes of C, then membership in the l-fold product is the block test blocksOK p L l (blocks_iff),
  so hitZ is true exactly when the dummy string hashes to the target or some string W passing the block test has
  true :: W hashing to the target (hit_iff). With C = CdW (Pnp2665) the test p is goodB together with agreement with f
  on ps ++ [y]; this is the shape of an NP verifier with witness W.
    * ex_of_cnt, cnt_of_ex, InL_app_l, InL_app_r, tag_of, preL_of, InL_prod_of, take_app', drop_app', take_drop',
      blocksOK, blocks_iff, hit_iff.
  CIC dependence: none.
-/
import found.Pnp2670
namespace Found.Pnp2671
set_option autoImplicit false
open Found.Pnp8 (InL)
open Found.Owf1 (count beqL)
open Found.Owf20 (rT)
open Found.Pnp2650 (preL prodL tens)
open Found.Pnp2654 (tagT zs dumL)

theorem ex_of_cnt (g : List Bool -> Bool) : forall l : List (List Bool), Nat.beq (count g l) 0 = false ->
    Exists fun x => InL x l /\ g x = true
  | [], h => nomatch h
  | a :: l, h => by
    cases ha : g a with
    | true => exact ⟨a, Or.inl rfl, ha⟩
    | false =>
      have h' : Nat.beq (count g l + cond (g a) 1 0) 0 = false := h
      rw [ha] at h'
      obtain ⟨x, hx, gx⟩ := ex_of_cnt g l h'
      exact ⟨x, Or.inr hx, gx⟩

theorem beq_add (c k : Nat) (h : Nat.beq c 0 = false) : Nat.beq (c + k) 0 = false := by
  cases c with
  | zero => exact nomatch h
  | succ c' => rw [Nat.succ_add]; rfl

theorem cnt_of_ex (g : List Bool -> Bool) (x : List Bool) (hg : g x = true) : forall l : List (List Bool), InL x l ->
    Nat.beq (count g l) 0 = false
  | [], h => nomatch h
  | a :: l, h => by
    show Nat.beq (count g l + cond (g a) 1 0) 0 = false
    cases h with
    | inl e => rw [<- e, hg]; rfl
    | inr h2 => exact beq_add _ _ (cnt_of_ex g x hg l h2)

theorem InL_app_l (z : List Bool) : forall A B : List (List Bool), InL z A -> InL z (A ++ B)
  | [], _, h => nomatch h
  | _ :: A, B, h => by
    cases h with
    | inl e => exact Or.inl e
    | inr h2 => exact Or.inr (InL_app_l z A B h2)

theorem InL_app_r (z : List Bool) : forall A B : List (List Bool), InL z B -> InL z (A ++ B)
  | [], _, h => h
  | _ :: A, B, h => Or.inr (InL_app_r z A B h)

theorem tag_of (w : List Bool) : forall T : List (List Bool), InL w T -> InL (true :: w) (tagT T)
  | [], h => nomatch h
  | _ :: T, h => by
    cases h with
    | inl e => rw [e]; exact Or.inl rfl
    | inr h2 => exact Or.inr (tag_of w T h2)

theorem preL_of (x w : List Bool) : forall L : List (List Bool), InL w L -> InL (x ++ w) (preL x L)
  | [], h => nomatch h
  | _ :: L, h => by
    cases h with
    | inl e => rw [e]; exact Or.inl rfl
    | inr h2 => exact Or.inr (preL_of x w L h2)

theorem InL_prod_of (x w : List Bool) (L : List (List Bool)) (hw : InL w L) :
    forall S : List (List Bool), InL x S -> InL (x ++ w) (prodL L S)
  | [], h => nomatch h
  | a :: S, h => by
    show InL (x ++ w) (preL a L ++ prodL L S)
    cases h with
    | inl e => rw [e]; exact InL_app_l _ _ _ (preL_of a w L hw)
    | inr h2 => exact InL_app_r _ _ _ (InL_prod_of x w L hw S h2)

theorem take_app' : forall (x w : List Bool), List.take x.length (x ++ w) = x
  | [], _ => rfl
  | b :: x, w => congrArg (b :: ·) (take_app' x w)

theorem drop_app' : forall (x w : List Bool), List.drop x.length (x ++ w) = w
  | [], _ => rfl
  | _ :: x, w => drop_app' x w

theorem take_drop' : forall (n : Nat) (z : List Bool), List.take n z ++ List.drop n z = z
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, b :: z => congrArg (b :: ·) (take_drop' n z)

/-- The block test: l blocks of length L, each accepted by p, and nothing more. -/
def blocksOK (p : List Bool -> Bool) (L : Nat) : Nat -> List Bool -> Bool
  | 0, [] => true
  | 0, _ :: _ => false
  | l + 1, W => p (List.take L W) && blocksOK p L l (List.drop L W)

/-- **Membership in the l-fold product is the block test.** -/
theorem blocks_iff (C : List (List Bool)) (L : Nat) (p : List Bool -> Bool)
    (hp : forall w, p w = true -> InL w C) (hC : forall w, InL w C -> p w = true /\ w.length = L) :
    forall (l : Nat) (z : List Bool), InL z (tens C l) <-> blocksOK p L l z = true
  | 0, z => by
    cases z with
    | nil => exact ⟨fun _ => rfl, fun _ => Or.inl rfl⟩
    | cons b z =>
      refine ⟨fun h => ?_, fun h => (nomatch h)⟩
      cases h with
      | inl e => exact nomatch e
      | inr h2 => exact nomatch h2
  | l + 1, z => by
    constructor
    · intro h
      obtain ⟨x, hx, w, hw, e⟩ := Found.Pnp2650.InL_prod z (tens C l) C h
      have hxC := hC x hx
      show (p (List.take L z) && blocksOK p L l (List.drop L z)) = true
      have t1 : List.take L (x ++ w) = x := by rw [<- hxC.2]; exact take_app' x w
      have d1 : List.drop L (x ++ w) = w := by rw [<- hxC.2]; exact drop_app' x w
      rw [e, t1, d1, hxC.1, (blocks_iff C L p hp hC l w).mp hw]
      rfl
    · intro h
      have h' : (p (List.take L z) && blocksOK p L l (List.drop L z)) = true := h
      have h1 := hp _ (Found.Pnp2665.and_l h')
      have h2 := (blocks_iff C L p hp hC l _).mpr (Found.Pnp2665.and_r h')
      have e := take_drop' L z
      show InL z (prodL (tens C l) C)
      rw [<- e]
      exact InL_prod_of _ _ _ h2 C h1

/-- **The counter's question as an existential question over blocks.** -/
theorem hit_iff (C : List (List Bool)) (L l m n : Nat) (p : List Bool -> Bool)
    (hp : forall w, p w = true -> InL w C) (hC : forall w, InL w C -> p w = true /\ w.length = L) (z : List Bool) :
    Found.Pnp2644.hitZ m n (dumL C l L) z = true <->
      (beqL (rT m (false :: zs (l * L)) (List.take (m * n) z)) (List.drop (m * n) z) = true \/
        Exists fun W => blocksOK p L l W = true /\ beqL (rT m (true :: W) (List.take (m * n) z)) (List.drop (m * n) z) = true) := by
  have key : Found.Pnp2644.hitZ m n (dumL C l L) z = true <->
      Nat.beq (count (fun x => beqL (rT m x (List.take (m * n) z)) (List.drop (m * n) z)) (dumL C l L)) 0 = false := by
    show (!(Nat.beq (count _ (dumL C l L)) 0)) = true <-> _
    cases Nat.beq (count (fun x => beqL (rT m x (List.take (m * n) z)) (List.drop (m * n) z)) (dumL C l L)) 0 with
    | true => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
    | false => exact ⟨fun _ => rfl, fun _ => rfl⟩
  refine key.trans ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, hx, gx⟩ := ex_of_cnt _ _ h
    cases Found.Pnp2650.InL_app_inv x _ _ hx with
    | inl ht =>
      obtain ⟨w, hw, e⟩ := Found.Pnp2654.InL_tag x _ ht
      rw [e] at gx
      exact Or.inr ⟨w, (blocks_iff C L p hp hC l w).mp hw, gx⟩
    | inr hd =>
      cases hd with
      | inl e => rw [e] at gx; exact Or.inl gx
      | inr h2 => exact nomatch h2
  · cases h with
    | inl hd => exact cnt_of_ex _ (false :: zs (l * L)) hd _ (InL_app_r _ _ [false :: zs (l * L)] (Or.inl rfl))
    | inr hw =>
      obtain ⟨W, hb, gw⟩ := hw
      exact cnt_of_ex _ (true :: W) gw _ (InL_app_l _ _ _ (tag_of W _ ((blocks_iff C L p hp hC l W).mpr hb)))

end Found.Pnp2671

#print axioms Found.Pnp2671.ex_of_cnt
#print axioms Found.Pnp2671.beq_add
#print axioms Found.Pnp2671.cnt_of_ex
#print axioms Found.Pnp2671.InL_app_l
#print axioms Found.Pnp2671.InL_app_r
#print axioms Found.Pnp2671.tag_of
#print axioms Found.Pnp2671.preL_of
#print axioms Found.Pnp2671.InL_prod_of
#print axioms Found.Pnp2671.take_app'
#print axioms Found.Pnp2671.drop_app'
#print axioms Found.Pnp2671.take_drop'
#print axioms Found.Pnp2671.blocks_iff
#print axioms Found.Pnp2671.hit_iff
