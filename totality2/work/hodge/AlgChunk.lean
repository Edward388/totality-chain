/-
  hodge/AlgChunk.lean — T41 goal G758a-6 (tool): a row check over a concatenation from checks over its parts, so the
  certificate tables of tools/alg_chunk.py are checked in small rfl chunks (one long `all` by rfl ran out of memory).
    all_app
  Lean 4 core.
-/

namespace AlgChunk

theorem all_app {α : Type} (p : α → Bool) : ∀ (a b : List α), a.all p = true → b.all p = true → (a ++ b).all p = true
  | [], _, _, hb => hb
  | x :: a, b, ha, hb => by
    have h : (p x && a.all p) = true := ha
    show (p x && (a ++ b).all p) = true
    cases hx : p x with
    | false => rw [hx] at h; exact Bool.noConfusion h
    | true => rw [hx] at h; exact all_app p a b h hb

end AlgChunk

#print axioms AlgChunk.all_app
