/-
  T330 piece 341. found/Pnp341 -- paths of decision trees (route W, algorithmic side: fourth
  piece toward satisfiability of bounded-depth circuits; the switching lemma encodes a long path
  of the canonical tree).

  A path is a list of (variable, answer) pairs followed from the root: at a query of v the pair
  (v, b) moves to the b-branch (Follows). A tree of height at least s has a path of length s
  (long_path). Following a path keeps the evaluation: if a total assignment a agrees with every
  answer of a path that ends at the subtree T', then T and T' give the same value at a
  (follow_eval).
    * Follows, Agrees;
    * long_path, follow_eval.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp340

namespace Found.Pnp341

open Found.Pnp339 (DT evalDT)
open Found.Pnp340 (mx ht le_mx_l le_mx_r)

/-- Follows p T T': the path p leads from the root of T to the subtree T'. -/
def Follows : List (Nat × Bool) -> DT -> DT -> Prop
  | [], T, T' => T' = T
  | _ :: _, .leaf _, _ => False
  | (w, b) :: p, .node v l r, T' => w = v /\ (match b with
    | true => Follows p r T'
    | false => Follows p l T')

/-- The assignment a gives every answer of the path. -/
def Agrees (a : Nat -> Bool) : List (Nat × Bool) -> Prop
  | [] => True
  | (w, b) :: p => a w = b /\ Agrees a p

/-- A tree of height at least s has a path of length s. -/
theorem long_path : forall (s : Nat) (T : DT), s <= ht T ->
    Exists fun p : List (Nat × Bool) => p.length = s /\ Exists fun T' => Follows p T T'
  | 0, T, _ => ⟨[], rfl, T, rfl⟩
  | s + 1, .leaf _, h => False.elim (Nat.not_succ_le_zero s h)
  | s + 1, .node v l r, h => by
    have h' : s <= mx (ht l) (ht r) := Nat.le_of_succ_le_succ h
    have key : forall (s : Nat) (a b : Nat), s <= mx a b -> s <= a \/ s <= b := by
      intro s a
      induction a generalizing s with
      | zero => intro b hb; exact Or.inr hb
      | succ a ih =>
        intro b hb
        cases b with
        | zero => exact Or.inl hb
        | succ b =>
          cases s with
          | zero => exact Or.inl (Nat.zero_le _)
          | succ s =>
            exact (ih s b (Nat.le_of_succ_le_succ hb)).elim
              (fun h1 => Or.inl (Nat.succ_le_succ h1)) (fun h2 => Or.inr (Nat.succ_le_succ h2))
    cases key s (ht l) (ht r) h' with
    | inl hl =>
      obtain ⟨p, hp, T', hf⟩ := long_path s l hl
      exact ⟨(v, false) :: p, congrArg Nat.succ hp, T', rfl, hf⟩
    | inr hr =>
      obtain ⟨p, hp, T', hf⟩ := long_path s r hr
      exact ⟨(v, true) :: p, congrArg Nat.succ hp, T', rfl, hf⟩

/-- Following a path that a agrees with keeps the value at a. -/
theorem follow_eval (a : Nat -> Bool) : forall (p : List (Nat × Bool)) (T T' : DT),
    Follows p T T' -> Agrees a p -> evalDT a T = evalDT a T'
  | [], _, _, hf, _ => by rw [hf]
  | _ :: _, .leaf _, _, hf, _ => False.elim hf
  | (w, b) :: p, .node v l r, T', hf, ha => by
    obtain ⟨ew, hf'⟩ := hf
    obtain ⟨hab, ha'⟩ := ha
    show (match a v with
      | true => evalDT a r
      | false => evalDT a l) = evalDT a T'
    rw [← ew, hab]
    cases b with
    | true => exact follow_eval a p r T' hf' ha'
    | false => exact follow_eval a p l T' hf' ha'

end Found.Pnp341

#print axioms Found.Pnp341.Follows
#print axioms Found.Pnp341.Agrees
#print axioms Found.Pnp341.long_path
#print axioms Found.Pnp341.follow_eval
