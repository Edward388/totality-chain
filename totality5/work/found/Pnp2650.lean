/-
  T330 piece 2650. found/Pnp2650 -- H67 path (i), piece K6d-5: the tensor power of a list of strings.
  tens S l is the list of all concatenations x_1 ++ ... ++ x_l with x_i in S. For S of n-bit strings:
    * cnt_tens: it has K^l entries (K = |S|);
    * len_tens: every entry has length l n;
    * d_tens: its number of equal pairs is D^l, with D the number of equal pairs of S (so distinct S gives D^l = K^l).
  With Pnp2644.thr_word and Pnp2646 this gives a constant-factor count of K^l, the input of the rounds of Pnp2648.
    * preL, prodL, tens, count_preL, count_prod, sumL_preL, sumL_prod, InL_prod, cnt_tens, len_tens, cnt_false, cnt_and,
      d_prod, d_tens.
  CIC dependence: none.
-/
import found.Pnp2649
import found.Owf41
namespace Found.Pnp2650
set_option autoImplicit false
open Found.Pnp8 (InL)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mulR)
open Found.Owf10 (sumL_bv)

def preL (x : List Bool) : List (List Bool) -> List (List Bool)
  | [] => []
  | w :: L => (x ++ w) :: preL x L

def prodL (L : List (List Bool)) : List (List Bool) -> List (List Bool)
  | [] => []
  | x :: S => preL x L ++ prodL L S

def tens (S : List (List Bool)) : Nat -> List (List Bool)
  | 0 => [[]]
  | l + 1 => prodL (tens S l) S

theorem count_preL (g : List Bool -> Bool) (x : List Bool) : forall L, count g (preL x L) = count (fun w => g (x ++ w)) L
  | [] => rfl
  | w :: L => by
    show count g (preL x L) + _ = count _ L + _
    rw [count_preL g x L]

theorem count_prod (g : List Bool -> Bool) (L : List (List Bool)) : forall S,
    count g (prodL L S) = sumL (fun x => count (fun w => g (x ++ w)) L) S
  | [] => rfl
  | x :: S => by
    show count g (preL x L ++ prodL L S) = sumL _ S + count _ L
    rw [Found.Owf1.count_app, count_preL, count_prod g L S, Nat.add_comm]

theorem sumL_preL (f : List Bool -> Nat) (x : List Bool) : forall L, sumL f (preL x L) = sumL (fun w => f (x ++ w)) L
  | [] => rfl
  | w :: L => by
    show sumL f (preL x L) + _ = sumL _ L + _
    rw [sumL_preL f x L]

theorem sumL_prod (f : List Bool -> Nat) (L : List (List Bool)) : forall S,
    sumL f (prodL L S) = sumL (fun x => sumL (fun w => f (x ++ w)) L) S
  | [] => rfl
  | x :: S => by
    show sumL f (preL x L ++ prodL L S) = sumL _ S + sumL _ L
    rw [Found.Owf8.sumL_app, sumL_preL, sumL_prod f L S, Nat.add_comm]

theorem InL_preL (z x : List Bool) : forall L, InL z (preL x L) -> Exists fun w => InL w L /\ z = x ++ w
  | [], h => nomatch h
  | w :: L, h => by
    cases h with
    | inl e => exact ⟨w, Or.inl rfl, e⟩
    | inr h' =>
      obtain ⟨w', hw, e⟩ := InL_preL z x L h'
      exact ⟨w', Or.inr hw, e⟩

theorem InL_app_inv (z : List Bool) : forall A B : List (List Bool), InL z (A ++ B) -> InL z A \/ InL z B
  | [], _, h => Or.inr h
  | a :: A, B, h => by
    cases h with
    | inl e => exact Or.inl (Or.inl e)
    | inr h' =>
      cases InL_app_inv z A B h' with
      | inl h1 => exact Or.inl (Or.inr h1)
      | inr h2 => exact Or.inr h2

theorem InL_prod (z : List Bool) (L : List (List Bool)) : forall S, InL z (prodL L S) ->
    Exists fun x => InL x S /\ Exists fun w => InL w L /\ z = x ++ w
  | [], h => nomatch h
  | x :: S, h => by
    cases InL_app_inv z _ _ h with
    | inl h1 =>
      obtain ⟨w, hw, e⟩ := InL_preL z x L h1
      exact ⟨x, Or.inl rfl, w, hw, e⟩
    | inr h2 =>
      obtain ⟨x', hx, w, hw, e⟩ := InL_prod z L S h2
      exact ⟨x', Or.inr hx, w, hw, e⟩

/-- **K^l entries.** -/
theorem cnt_tens (S : List (List Bool)) : forall l, count (fun _ => true) (tens S l) = count (fun _ => true) S ^ l
  | 0 => rfl
  | l + 1 => by
    show count (fun _ => true) (prodL (tens S l) S) = _
    rw [count_prod, Found.Owf20.sumL_const_eq, cnt_tens S l]
    show _ = count (fun _ => true) S ^ l * count (fun _ => true) S
    exact Nat.mul_comm _ _

/-- **Entries have length l n.** -/
theorem len_tens (S : List (List Bool)) (n : Nat) (hS : forall x, InL x S -> x.length = n) :
    forall l z, InL z (tens S l) -> z.length = l * n
  | 0, z, h => by
    cases h with
    | inl e => rw [e]; exact (Nat.zero_mul n).symm
    | inr h' => exact False.elim h'
  | l + 1, z, h => by
    obtain ⟨x, hx, w, hw, e⟩ := InL_prod z (tens S l) S h
    rw [e, Found.Pnp2557.len_app, hS x hx, len_tens S n hS l w hw]
    show n + l * n = (l + 1) * n
    rw [Nat.succ_mul, Nat.add_comm]

theorem cnt_false : forall L : List (List Bool), count (fun _ => false) L = 0
  | [] => rfl
  | _ :: L => by show count _ L + 0 = 0; rw [cnt_false L]

theorem cnt_and (b : Bool) (p : List Bool -> Bool) (L : List (List Bool)) :
    count (fun w => b && p w) L = bv b * count p L := by
  cases b with
  | true => exact (Nat.one_mul _).symm
  | false =>
    show count (fun _ => false) L = 0 * _
    rw [Nat.zero_mul]
    exact cnt_false L

/-- **Equal pairs multiply.** -/
theorem d_prod (S L : List (List Bool)) (n : Nat) (hS : forall x, InL x S -> x.length = n) :
    sumL (fun z => count (fun z' => beqL z' z) (prodL L S)) (prodL L S) =
      sumL (fun x => count (fun x' => beqL x' x) S) S * sumL (fun w => count (fun w' => beqL w' w) L) L := by
  rw [sumL_prod, <- sumL_mulR]
  apply Found.Owf18.sumL_congr_mem
  intro x hx
  have step : forall w, count (fun z' => beqL z' (x ++ w)) (prodL L S) =
      count (fun x' => beqL x' x) S * count (fun w' => beqL w' w) L := fun w => by
    rw [count_prod]
    have e1 : sumL (fun x' => count (fun w' => beqL (x' ++ w') (x ++ w)) L) S =
        sumL (fun x' => bv (beqL x' x) * count (fun w' => beqL w' w) L) S :=
      Found.Owf18.sumL_congr_mem _ _ S (fun x' hx' => by
        rw [Found.Owf3.count_ext (fun w' => beqL (x' ++ w') (x ++ w)) (fun w' => beqL x' x && beqL w' w)
          (fun w' => Found.Owf41.beqL_app x' x w' w ((hS x' hx').trans (hS x hx).symm)) L]
        exact cnt_and _ _ L)
    rw [e1, sumL_mulR, sumL_bv]
  rw [Found.Owf10.sumL_congr _ _ step L]
  exact Found.Owf33.sumL_mulL _ _ L

/-- **D^l equal pairs.** -/
theorem d_tens (S : List (List Bool)) (n : Nat) (hS : forall x, InL x S -> x.length = n) : forall l,
    sumL (fun z => count (fun z' => beqL z' z) (tens S l)) (tens S l) = sumL (fun x => count (fun x' => beqL x' x) S) S ^ l
  | 0 => rfl
  | l + 1 => by
    show sumL (fun z => count (fun z' => beqL z' z) (prodL (tens S l) S)) (prodL (tens S l) S) = _
    rw [d_prod S (tens S l) n hS, d_tens S n hS l]
    exact Nat.mul_comm _ _

end Found.Pnp2650

#print axioms Found.Pnp2650.count_preL
#print axioms Found.Pnp2650.count_prod
#print axioms Found.Pnp2650.sumL_preL
#print axioms Found.Pnp2650.sumL_prod
#print axioms Found.Pnp2650.InL_preL
#print axioms Found.Pnp2650.InL_app_inv
#print axioms Found.Pnp2650.InL_prod
#print axioms Found.Pnp2650.cnt_tens
#print axioms Found.Pnp2650.len_tens
#print axioms Found.Pnp2650.cnt_false
#print axioms Found.Pnp2650.cnt_and
#print axioms Found.Pnp2650.d_prod
#print axioms Found.Pnp2650.d_tens
