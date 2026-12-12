/-
  lib/HeckeConverse2.lean — T46 shared library (G1468, agent1 T51): global converse of the Hecke eigen-equations.

    prime_dvd_pp   q, p prime, q ∣ p^r ⇒ q = p
    eig_all        a multiplicative on coprime pairs, with the prime-power recursion
                   a(p^(r+2)) = a(p)a(p^(r+1)) − c(p)a(p^r) and the constant-term condition at every prime p
                   ⇒ a is a T_p-eigenvector (eigenvalue a(p), weight factor c(p)) for every prime p.
  Together with LibHeckeMult this characterizes normalized Hecke eigenvectors by multiplicativity + recursion.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeConverse

namespace LibHeckeConverse2
open DetChain LibRing LibMod LibHeckeOp LibHeckeEigen LibHeckeMult LibPrimePow LibHeckeConverse

variable {R : Type} (K : CRing R)

theorem prime_dvd_pp {p q : Nat} (hq : Prime q) (hp : Prime p) : ∀ r, q ∣ pp p r → q = p
  | 0, h => by
    have h2 := LibPrimePow.le_of_dvd (Nat.zero_lt_succ 0) h
    exact absurd (Nat.lt_of_lt_of_le hq.1 h2) (Nat.lt_irrefl 1)
  | r + 1, h => by
    cases LibGcd.euclid_prime hq.2 h with
    | inl h1 =>
      cases hp.2 q h1 with
      | inl e => rw [e] at hq; exact absurd hq.1 (Nat.lt_irrefl 1)
      | inr e => exact e
    | inr h1 => exact prime_dvd_pp hq hp r h1

theorem eig_all (c : Nat → R) (a : Nat → R)
    (hmul : ∀ m n, 0 < m → (∀ q, Prime q → q ∣ m → ¬ q ∣ n) → a (m * n) = K.mul (a m) (a n))
    (hrec : ∀ p, Prime p → ∀ r, a (pp p (r + 2)) = K.add (K.mul (a p) (a (pp p (r + 1)))) (K.neg (K.mul (c p) (a (pp p r)))))
    (h0 : ∀ p, Prime p → K.add (a 0) (K.mul (c p) (a 0)) = K.mul (a p) (a 0)) :
    ∀ p, Prime p → ∀ n, hk K p (c p) a n = K.mul (a p) (a n) := by
  intro p hp n
  have hp0 : 0 < p := Nat.lt_trans (Nat.zero_lt_succ 0) hp.1
  refine eig_of_mult K hp.1 (c p) a (fun r m hpm => ?_) (hrec p hp) (h0 p hp) n
  refine hmul (pp p r) m ?_ (fun q hq hqd => ?_)
  · rw [pp_pow]; exact LibPrimePow.pow_pos hp0 r
  · rw [prime_dvd_pp hq hp r hqd]; exact hpm

end LibHeckeConverse2

#print axioms LibHeckeConverse2.prime_dvd_pp
#print axioms LibHeckeConverse2.eig_all
