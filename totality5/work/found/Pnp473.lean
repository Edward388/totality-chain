/-
  T330 piece 473. found/Pnp473 -- choosing the best group by computation, and the nested count in
  product form (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012, Lemma 3.3 and
  Lemma 3.6, with the random star set replaced by the least loaded one).

  amin g U is the first element of U whose list g u is shortest; it is in U when U is not empty
  (amin_mem), no element has a shorter list (amin_le), so it carries at most the average:
  |g (amin g U)| * |U| <= |concatenation| (avg_min). If the choices at level n, multiplied by q n,
  are at most B n under an invariant kept by every choice, then the nested enumeration of
  Pnp464, multiplied by the product of the q n, is at most the product of the B n (nest_len2).
    * amin;
    * amin_mem, amin_le, avg_min, nest_len2.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp470
import found.Pnp446
import found.Pnp464
import lib.Semi

namespace Found.Pnp473

open Found.Pnp446 (bindL)
open Found.Pnp464 (nest prodB len_app len_consAll)

theorem rd (a b P : Nat) : (a + b) * P = a * P + b * P := by lib_nat
theorem rd1 (a P : Nat) : (a + 1) * P = P + a * P := by lib_nat
theorem ld1 (a v : Nat) : a * (v + 1) = a + a * v := by lib_nat
theorem m1 (a b c : Nat) : a * (b * c) = (a * c) * b := by lib_nat
theorem m2 (a b c : Nat) : a * b * c = (a * c) * b := by lib_nat
theorem mulm (a b : Nat) (h : a <= b) : forall c : Nat, a * c <= b * c
  | 0 => Nat.le_refl 0
  | c + 1 => Nat.add_le_add (mulm a b h c) h

/-- Choose by a Boolean. -/
def pickB {α : Type} : Bool -> α -> α -> Option α
  | true, x, _ => some x
  | false, _, y => some y

/-- Keep x or the candidate, whichever has the shorter list. -/
def ast {α β : Type} (g : α -> List β) (x : α) : Option α -> Option α
  | none => some x
  | some y => pickB (Nat.ble (g x).length (g y).length) x y

/-- The first element with the shortest list. -/
def amin {α β : Type} (g : α -> List β) : List α -> Option α
  | [] => none
  | x :: U =>
    ast g x (amin g U)

theorem amin_mem {α β : Type} (g : α -> List β) : forall (U : List α) (y : α), amin g U = some y -> y ∈ U
  | [], _, h => nomatch h
  | x :: U, y, h => by
    revert h
    show ast g x (amin g U) = some y -> y ∈ x :: U
    cases e : amin g U with
    | none =>
      intro h
      cases h
      exact List.Mem.head _
    | some z =>
      show pickB (Nat.ble (g x).length (g z).length) x z = some y -> y ∈ x :: U
      cases eb : Nat.ble (g x).length (g z).length with
      | true =>
        intro h
        cases h
        exact List.Mem.head _
      | false =>
        intro h
        cases h
        exact List.Mem.tail _ (amin_mem g U _ e)

theorem amin_some {α β : Type} (g : α -> List β) : forall U : List α, Not (U = []) -> Exists fun y => amin g U = some y
  | [], h => False.elim (h rfl)
  | x :: U, _ => by
    show Exists fun y => ast g x (amin g U) = some y
    cases amin g U with
    | none => exact ⟨x, rfl⟩
    | some z =>
      show Exists fun y => pickB (Nat.ble (g x).length (g z).length) x z = some y
      cases Nat.ble (g x).length (g z).length with
      | true => exact ⟨x, rfl⟩
      | false => exact ⟨z, rfl⟩

theorem amin_le {α β : Type} (g : α -> List β) : forall (U : List α) (y : α), amin g U = some y ->
    forall z, z ∈ U -> (g y).length <= (g z).length
  | [], _, h, _, _ => nomatch h
  | x :: U, y, h, z, hz => by
    revert h
    show ast g x (amin g U) = some y -> (g y).length <= (g z).length
    cases e : amin g U with
    | none =>
      intro h
      cases h
      cases hz with
      | head => exact Nat.le_refl _
      | tail _ hz' =>
        cases U with
        | nil => cases hz'
        | cons x' U' =>
          obtain ⟨w, hw⟩ := amin_some g (x' :: U') (fun h0 => nomatch h0)
          rw [e] at hw
          cases hw
    | some w =>
      have hw := amin_le g U w e
      show pickB (Nat.ble (g x).length (g w).length) x w = some y -> (g y).length <= (g z).length
      cases eb : Nat.ble (g x).length (g w).length with
      | true =>
        intro h
        cases h
        have hxw : (g x).length <= (g w).length := Nat.le_of_ble_eq_true eb
        cases hz with
        | head => exact Nat.le_refl _
        | tail _ hz' => exact Nat.le_trans hxw (hw z hz')
      | false =>
        intro h
        have e2 : y = w := (Option.some.inj h).symm
        rw [e2]
        have hwx : (g w).length <= (g x).length := by
          cases Nat.lt_or_ge (g x).length (g w).length with
          | inl hlt =>
            have := Nat.ble_eq_true_of_le (Nat.le_of_lt hlt)
            rw [eb] at this
            cases this
          | inr hge => exact hge
        cases hz with
        | head => exact hwx
        | tail _ hz' => exact hw z hz'

/-- The least loaded element carries at most the average. -/
theorem avg_min {α β : Type} (g : α -> List β) : forall (U : List α) (y : α), amin g U = some y ->
    (g y).length * U.length <= (bindL U g).length := by
  intro U y hy
  have key : forall V : List α, (forall z, z ∈ V -> (g y).length <= (g z).length) ->
      (g y).length * V.length <= (bindL V g).length := by
    intro V
    induction V with
    | nil => intro _; show (g y).length * 0 <= 0; rw [Nat.mul_zero]; exact Nat.le_refl 0
    | cons z V ih =>
      intro hV
      show (g y).length * (V.length + 1) <= (g z ++ bindL V g).length
      rw [len_app, ld1]
      exact Nat.add_le_add (hV z (List.Mem.head _)) (ih (fun w hw => hV w (List.Mem.tail _ hw)))
  exact key U (amin_le g U y hy)

/-- The nested count in product form. -/
theorem nest_len2 {S X : Type} (C : Nat -> S -> List X) (step : Nat -> S -> X -> S) (Inv : Nat -> S -> Prop)
    (q B : Nat -> Nat) (hkeep : forall n s x, Inv (n + 1) s -> x ∈ C n s -> Inv n (step n s x))
    (hB : forall n s, Inv (n + 1) s -> (C n s).length * q n <= B n) :
    forall (n : Nat) (s : S), Inv n s -> (nest C step n s).length * prodB q n <= prodB B n
  | 0, _, _ => Nat.le_refl 1
  | n + 1, s, hi => by
    show (Found.Pnp464.bindL (fun x => Found.Pnp464.consAll x (nest C step n (step n s x))) (C n s)).length *
      (q n * prodB q n) <= B n * prodB B n
    have hsub : forall L : List X, (forall x, x ∈ L -> x ∈ C n s) ->
        (Found.Pnp464.bindL (fun x => Found.Pnp464.consAll x (nest C step n (step n s x))) L).length * prodB q n
          <= L.length * prodB B n := by
      intro L
      induction L with
      | nil => intro _; show 0 * prodB q n <= 0 * prodB B n; rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.le_refl 0
      | cons x L ih =>
        intro hL
        show (Found.Pnp464.consAll x (nest C step n (step n s x)) ++
            Found.Pnp464.bindL (fun x => Found.Pnp464.consAll x (nest C step n (step n s x))) L).length * prodB q n
          <= (L.length + 1) * prodB B n
        rw [len_app, len_consAll, rd1, rd]
        exact Nat.add_le_add
          (nest_len2 C step Inv q B hkeep hB n (step n s x) (hkeep n s x hi (hL x (List.Mem.head _))))
          (ih (fun y hy => hL y (List.Mem.tail _ hy)))
    have h1 := hsub (C n s) (fun x hx => hx)
    have h2 := mulm _ _ (hB n s hi) (prodB B n)
    have e1 : (Found.Pnp464.bindL (fun x => Found.Pnp464.consAll x (nest C step n (step n s x))) (C n s)).length *
        (q n * prodB q n) =
        ((Found.Pnp464.bindL (fun x => Found.Pnp464.consAll x (nest C step n (step n s x))) (C n s)).length *
          prodB q n) * q n := by
      exact m1 _ _ _
    have e2 : (C n s).length * q n * prodB B n = ((C n s).length * prodB B n) * q n := by
      exact m2 _ _ _
    rw [e1]
    rw [e2] at h2
    exact Nat.le_trans (mulm _ _ h1 (q n)) h2

end Found.Pnp473

#print axioms Found.Pnp473.rd
#print axioms Found.Pnp473.rd1
#print axioms Found.Pnp473.ld1
#print axioms Found.Pnp473.m1
#print axioms Found.Pnp473.m2
#print axioms Found.Pnp473.mulm
#print axioms Found.Pnp473.amin_mem
#print axioms Found.Pnp473.amin_some
#print axioms Found.Pnp473.amin_le
#print axioms Found.Pnp473.avg_min
#print axioms Found.Pnp473.nest_len2
