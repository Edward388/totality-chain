/-
  T198 line. found/MarkovK1 — Markov's principle is realized in Kleene's
  first algebra (found/EffectiveK1): for a decidable predicate given by a
  program e (always answering 0 or 1), the μ-search program μn.e(n) is a
  uniform realizer of ¬¬∃n (e n = 0) → ∃n (e n = 0).  The metatheory step
  ¬¬∃ → ∃ is taken in the classical point (found/ClassicalPoint), as for the
  effective topos.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.EffectiveK1
import found.ClassicalPoint

namespace Found

namespace MK

open CT3 CP

/-- the uniform realizer: search for the first n with e(n) = 0 -/
def mpProg (e : MR) : MR := .mu (.comp e [.proj 0])

theorem ev_f (e : MR) (j v : Nat) (h : Ev e [j] v) : Ev (.comp e [.proj 0]) (j :: []) v :=
  .comp (.cons (.proj 0 [j]) (.nil _)) h

theorem search (e : MR) (hdec : ∀ n, Ev e [n] 0 ∨ Ev e [n] 1) :
    (k j : Nat) → Ev e [j + k] 0 → ∃ m, MuS (.comp e [.proj 0]) [] j m ∧ Ev e [m] 0
  | 0, j, h => ⟨j, .stop (ev_f e j 0 h), h⟩
  | k + 1, j, h => (hdec j).elim
      (fun h0 => ⟨j, .stop (ev_f e j 0 h0), h0⟩)
      (fun h1 => match search e hdec k (j + 1) (by rw [Nat.add_right_comm, Nat.add_assoc]; exact h) with
        | ⟨m, ms, hm⟩ => ⟨m, .next (ev_f e j 1 h1) ms, hm⟩)

/-- Markov's principle, realized: the search program halts at a witness -/
theorem mp_realized (K : Classical') (e : MR) (hdec : ∀ n, Ev e [n] 0 ∨ Ev e [n] 1)
    (h : ¬ ¬ ∃ n, Ev e [n] 0) : ∃ m, Ev (mpProg e) [] m ∧ Ev e [m] 0 :=
  match dne K _ h with
  | ⟨n, hn⟩ => match search e hdec n 0 (by rw [Nat.zero_add]; exact hn) with
    | ⟨m, ms, hm⟩ => ⟨m, .mu ms, hm⟩

end MK

end Found

#print axioms Found.MK.search
#print axioms Found.MK.mp_realized
#print axioms Found.MK.ev_f
