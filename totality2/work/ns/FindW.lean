/-
  ns/FindW.lean — T37 goal NS-CN1c-9e4j (3q2) (a witness without choice): from a proof that some element of a list
  l satisfies a Boolean test p, a search through l gives an element with the test true as data (a subtype), with no
  choice principle. This turns the Prop-level grid fixed point of ns/GridFix (one of finitely many candidate lists)
  into a function of the datum, so that a Crank-Nicolson run can be built by recursion on the time step.
    find_w      the search
    find_w_mem, find_w_p   its two properties
  Lean 4 core only. Proofs by hand.
-/

namespace FindW

/-- **The first element of l with p true**, given that one exists. -/
def find_w {α : Type} (p : α → Bool) : (l : List α) → (∃ x, x ∈ l ∧ p x = true) → {x : α // x ∈ l ∧ p x = true}
  | [], h => False.elim (Exists.elim h (fun _ hx => nomatch hx.1))
  | a :: t, h =>
    match hp : p a with
    | true => ⟨a, List.Mem.head _, hp⟩
    | false =>
      let r := find_w p t (Exists.elim h (fun x hx => by
        cases hx.1 with
        | head => exact Bool.noConfusion (hp.symm.trans hx.2)
        | tail _ hm => exact ⟨x, hm, hx.2⟩))
      ⟨r.1, List.Mem.tail _ r.2.1, r.2.2⟩

theorem find_w_mem {α : Type} (p : α → Bool) (l : List α) (h : ∃ x, x ∈ l ∧ p x = true) : (find_w p l h).1 ∈ l :=
  (find_w p l h).2.1

theorem find_w_p {α : Type} (p : α → Bool) (l : List α) (h : ∃ x, x ∈ l ∧ p x = true) : p (find_w p l h).1 = true :=
  (find_w p l h).2.2

end FindW

#print axioms FindW.find_w
#print axioms FindW.find_w_mem
#print axioms FindW.find_w_p
