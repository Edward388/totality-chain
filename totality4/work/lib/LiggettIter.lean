/-
  lib/LiggettIter.lean — T46 shared library (G1350, step 2): iterating Liggett's linear-factor step.

  Ordered commutative ring (YMChain.ORing) with 1 ≠ 0. For a list L of pairs (s, t) with s, t > 0:
    iter n L β      apply G-steps (LibLiggettFin.gg) for the factors of L, starting at degree n
    iter_lc         β ≥ 0 log-concave with support exactly [0, n] ⇒ iter n L β ≥ 0 log-concave with support exactly [0, n + |L|]
  (each step is the ULC(n) → ULC(n+1) step for multiplication by s + t x, LibLiggettLink.link)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LiggettFin

namespace LibLiggettIter
open DetChain LibRing YMChain LibLiggettFin

variable {R : Type} (K : CRing R) (O : ORing K)

def iter : Nat → List (R × R) → (Nat → R) → (Nat → R)
  | _, [], β => β
  | n, p :: L, β => iter (n + 1) L (gg K n p.1 p.2 β)

/-- Finitely supported log-concavity, support exactly [0, n]. -/
def FinLC (n : Nat) (β : Nat → R) : Prop :=
  (∀ k, O.le K.zero (β k)) ∧ (∀ k, O.le (K.mul (β k) (β (k + 2))) (K.mul (β (k + 1)) (β (k + 1)))) ∧
  (∀ k, k ≤ n → β k ≠ K.zero) ∧ (∀ k, n < k → β k = K.zero)

theorem step_lc (h10 : K.one ≠ K.zero) (n : Nat) (s t : R) (hs : Pos K O s) (ht : Pos K O t) (β : Nat → R)
    (h : FinLC K O n β) : FinLC K O (n + 1) (gg K n s t β) :=
  ⟨gg_nonneg K O n s t β hs ht h.1, gg_lc K O n s t β hs ht h.1 h.2.1 h.2.2.1 h.2.2.2,
    fun k hk => gg_ne_zero K O n s t β hs ht h.1 h.2.2.1 h10 k hk, fun k hk => gg_zero K n s t β h.2.2.2 k hk⟩

/-- **Iterated Liggett step.** -/
theorem iter_lc (h10 : K.one ≠ K.zero) : ∀ (L : List (R × R)) (n : Nat) (β : Nat → R),
    (∀ p, p ∈ L → Pos K O p.1 ∧ Pos K O p.2) → FinLC K O n β → FinLC K O (n + L.length) (iter K n L β)
  | [], n, β, _, h => h
  | p :: L, n, β, hL, h => by
    have hp := hL p (List.Mem.head L)
    have h1 := step_lc K O h10 n p.1 p.2 hp.1 hp.2 β h
    have ih := iter_lc h10 L (n + 1) (gg K n p.1 p.2 β) (fun q hq => hL q (List.Mem.tail p hq)) h1
    show FinLC K O (n + (L.length + 1)) (iter K (n + 1) L (gg K n p.1 p.2 β))
    rw [show n + (L.length + 1) = n + 1 + L.length by lib_nat]
    exact ih

end LibLiggettIter

#print axioms LibLiggettIter.step_lc
#print axioms LibLiggettIter.iter_lc
