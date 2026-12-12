/-
  T330 piece 464. found/Pnp464 -- counting a nested enumeration level by level (route W,
  algorithmic side: the product bound behind Impagliazzo, Matthews and Paturi 2012, Lemma 3.6).

  A nested enumeration has a state s, a list of choices C n s at level n and a successor state
  step n s x for each choice. nest n s lists all choice sequences of length n. If an invariant Inv
  is kept by every choice and, under it, the choices at level n number at most B n, then nest n s
  has at most prodB B n = B (n - 1) * ... * B 0 elements (nest_len).
    * bindL, consAll, nest, prodB;
    * len_app, len_consAll, len_bindL_le, nest_len.
  Written with ASCII forms only. CIC dependence: none.
-/

namespace Found.Pnp464

def bindL {α β : Type} (g : α -> List β) : List α -> List β
  | [] => []
  | x :: xs => g x ++ bindL g xs

def consAll {X : Type} (x : X) : List (List X) -> List (List X)
  | [] => []
  | l :: ls => (x :: l) :: consAll x ls

/-- All choice sequences of length n. -/
def nest {S X : Type} (C : Nat -> S -> List X) (step : Nat -> S -> X -> S) : Nat -> S -> List (List X)
  | 0, _ => [[]]
  | n + 1, s => bindL (fun x => consAll x (nest C step n (step n s x))) (C n s)

def prodB (B : Nat -> Nat) : Nat -> Nat
  | 0 => 1
  | n + 1 => B n * prodB B n

theorem len_app {α : Type} : forall (l1 l2 : List α), (l1 ++ l2).length = l1.length + l2.length
  | [], l2 => (Nat.zero_add l2.length).symm
  | _ :: t, l2 => by
    show (t ++ l2).length + 1 = (t.length + 1) + l2.length
    rw [len_app t l2, Nat.add_assoc, Nat.add_comm l2.length 1, ← Nat.add_assoc]

theorem len_consAll {X : Type} (x : X) : forall L : List (List X), (consAll x L).length = L.length
  | [] => rfl
  | _ :: t => congrArg (fun z => z + 1) (len_consAll x t)

theorem len_bindL_le {α β : Type} (g : α -> List β) (B : Nat) (hb : forall x, (g x).length <= B) :
    forall l : List α, (bindL g l).length <= l.length * B
  | [] => by
    show 0 <= 0 * B
    rw [Nat.zero_mul]; exact Nat.le_refl 0
  | x :: xs => by
    show (g x ++ bindL g xs).length <= (xs.length + 1) * B
    rw [len_app, Nat.succ_mul, Nat.add_comm (xs.length * B) B]
    exact Nat.add_le_add (hb x) (len_bindL_le g B hb xs)

theorem len_bindL_mem {α β : Type} (g : α -> List β) (B : Nat) :
    forall l : List α, (forall x, x ∈ l -> (g x).length <= B) -> (bindL g l).length <= l.length * B
  | [], _ => by
    show 0 <= 0 * B
    rw [Nat.zero_mul]; exact Nat.le_refl 0
  | x :: xs, hb => by
    show (g x ++ bindL g xs).length <= (xs.length + 1) * B
    rw [len_app, Nat.succ_mul, Nat.add_comm (xs.length * B) B]
    exact Nat.add_le_add (hb x (.head _)) (len_bindL_mem g B xs (fun y hy => hb y (.tail _ hy)))

/-- The product bound for a nested enumeration. -/
theorem nest_len {S X : Type} (C : Nat -> S -> List X) (step : Nat -> S -> X -> S) (Inv : Nat -> S -> Prop)
    (B : Nat -> Nat) (hkeep : forall n s x, Inv (n + 1) s -> x ∈ C n s -> Inv n (step n s x))
    (hB : forall n s, Inv (n + 1) s -> (C n s).length <= B n) :
    forall (n : Nat) (s : S), Inv n s -> (nest C step n s).length <= prodB B n
  | 0, _, _ => Nat.le_refl 1
  | n + 1, s, hi => by
    show (bindL (fun x => consAll x (nest C step n (step n s x))) (C n s)).length <= B n * prodB B n
    have h1 := len_bindL_mem (fun x => consAll x (nest C step n (step n s x))) (prodB B n) (C n s)
      (fun x hx => by
        show (consAll x (nest C step n (step n s x))).length <= prodB B n
        rw [len_consAll]
        exact nest_len C step Inv B hkeep hB n (step n s x) (hkeep n s x hi hx))
    exact Nat.le_trans h1 (Nat.mul_le_mul_right (prodB B n) (hB n s hi))

end Found.Pnp464

#print axioms Found.Pnp464.len_app
#print axioms Found.Pnp464.len_consAll
#print axioms Found.Pnp464.len_bindL_le
#print axioms Found.Pnp464.len_bindL_mem
#print axioms Found.Pnp464.nest_len
