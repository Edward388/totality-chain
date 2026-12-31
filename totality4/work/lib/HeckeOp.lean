/-
  lib/HeckeOp.lean — T46 shared library (G1441, agent1 T51): Hecke operators on coefficient sequences commute.

  For a coefficient sequence a : Nat → R (any commutative ring), a prime p and c ∈ R (c = p^(k−1) in weight k):
    hk p c a n = a(p n) + [p ∣ n]·c·a(n/p)        (T_p on q-expansions, trivial character; [p ∣ n] via md, n/p via dv)
    hk_mul     hk p c a (p u) = a(p p u) + c·a(u)
    hk_nd      p ∤ n ⇒ hk p c a n = a(p n)
    hk_comm    p ≠ q primes ⇒ hk p cp (hk q cq a) n = hk q cq (hk p cp a) n   for every n
  Primes are given as 1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p (LibGcd.euclid_prime). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ModN
import lib.Gcd

namespace LibHeckeOp
open DetChain LibRing LibMod

variable {R : Type} (K : CRing R)

/-- The Hecke operator T_p on coefficient sequences, with weight factor c. -/
def hk (p : Nat) (c : R) (a : Nat → R) (n : Nat) : R :=
  K.add (a (p * n)) (cond (Nat.beq (md p n) 0) (K.mul c (a (dv p n))) K.zero)

theorem hk_mul {p : Nat} (hp : 0 < p) (c : R) (a : Nat → R) (u : Nat) :
    hk K p c a (p * u) = K.add (a (p * (p * u))) (K.mul c (a u)) := by
  have h := md_unique (n := p) (a := p * u) (q := u) (r := 0) hp (by lib_nat)
  unfold hk
  rw [h.1, h.2]
  rfl

theorem hk_nd {p n r : Nat} (h : md p n = r + 1) (c : R) (a : Nat → R) :
    hk K p c a n = K.add (a (p * n)) K.zero := by
  unfold hk
  rw [h]
  rfl

theorem md_ne_of_not_dvd {p n : Nat} (_hp : 0 < p) (h : ¬ p ∣ n) : ∃ r, md p n = r + 1 := by
  cases e : md p n with
  | zero => exact absurd (dvd_of_md_zero e) h
  | succ r => exact ⟨r, rfl⟩

theorem not_dvd_of_md {p n r : Nat} (hp : 0 < p) (h : md p n = r + 1) : ¬ p ∣ n := by
  intro hd
  rw [md_zero_of_dvd hp hd] at h
  exact Nat.noConfusion h

theorem dvd_mul_left' (q u : Nat) : q ∣ u → ∀ p, q ∣ p * u := by
  intro ⟨w, hw⟩ p
  exact ⟨p * w, by rw [hw]; lib_nat⟩

/-- q ∤ n and q ∤ p (q prime) ⇒ q ∤ p n. -/
theorem nd_mul {q p n : Nat} (hq : ∀ d, d ∣ q → d = 1 ∨ d = q) (hqp : ¬ q ∣ p) (hqn : ¬ q ∣ n) : ¬ q ∣ p * n := by
  intro h
  cases LibGcd.euclid_prime hq h with
  | inl h1 => exact hqp h1
  | inr h2 => exact hqn h2

theorem not_dvd_prime {p q : Nat} (hq1 : 1 < q) (hp : ∀ d, d ∣ p → d = 1 ∨ d = p) (hne : q ≠ p) : ¬ q ∣ p := by
  intro h
  cases hp q h with
  | inl h1 => rw [h1] at hq1; exact Nat.lt_irrefl 1 hq1
  | inr h2 => exact hne h2

theorem split {p n : Nat} (_hp : 0 < p) : (∃ r, md p n = r + 1) ∨ n = p * dv p n := by
  cases e : md p n with
  | zero => exact Or.inr ((spec p n).trans (by rw [e]; lib_nat))
  | succ r => exact Or.inl ⟨r, rfl⟩

theorem hk_comm {p q : Nat} (hp1 : 1 < p) (hq1 : 1 < q) (hp : ∀ d, d ∣ p → d = 1 ∨ d = p)
    (hq : ∀ d, d ∣ q → d = 1 ∨ d = q) (hne : p ≠ q) (cp cq : R) (a : Nat → R) (n : Nat) :
    hk K p cp (hk K q cq a) n = hk K q cq (hk K p cp a) n := by
  have hp0 : 0 < p := Nat.lt_trans (Nat.zero_lt_succ 0) hp1
  have hq0 : 0 < q := Nat.lt_trans (Nat.zero_lt_succ 0) hq1
  have hqp : ¬ q ∣ p := not_dvd_prime hq1 hp (fun h => hne h.symm)
  have hpq : ¬ p ∣ q := not_dvd_prime hp1 hq hne
  cases split (n := n) hp0 with
  | inl hpn =>
    obtain ⟨r, hr⟩ := hpn
    have hpn' := not_dvd_of_md hp0 hr
    cases split (n := n) hq0 with
    | inl hqn =>
      -- p ∤ n, q ∤ n
      obtain ⟨s, hs⟩ := hqn
      have hqn' := not_dvd_of_md hq0 hs
      obtain ⟨r1, h1⟩ := md_ne_of_not_dvd hq0 (nd_mul hq hqp hqn')
      obtain ⟨s1, h2⟩ := md_ne_of_not_dvd hp0 (nd_mul hp hpq hpn')
      rw [hk_nd K hr, hk_nd K hs, hk_nd K h1, hk_nd K h2, show q * (p * n) = p * (q * n) by lib_nat]
    | inr hqn =>
      -- p ∤ n, n = q u
      generalize dv q n = u at hqn
      subst hqn
      have hpu : ¬ p ∣ u := fun h => hpn' (dvd_mul_left' p u h q)
      obtain ⟨r1, h1⟩ := md_ne_of_not_dvd hp0 (nd_mul hp hpq (nd_mul hp hpq hpu))
      obtain ⟨s1, h2⟩ := md_ne_of_not_dvd hp0 hpu
      have L : hk K p cp (hk K q cq a) (q * u) = K.add (K.add (a (q * (q * (p * u)))) (K.mul cq (a (p * u)))) K.zero := by
        rw [hk_nd K hr, show p * (q * u) = q * (p * u) by lib_nat, hk_mul K hq0]
      have Rr : hk K q cq (hk K p cp a) (q * u)
          = K.add (K.add (a (p * (q * (q * u)))) K.zero) (K.mul cq (K.add (a (p * u)) K.zero)) := by
        rw [hk_mul K hq0, hk_nd K h1, hk_nd K h2]
      rw [L, Rr, show q * (q * (p * u)) = p * (q * (q * u)) by lib_nat]
      lib_ring
  | inr hpn =>
    generalize dv p n = u at hpn
    subst hpn
    cases split (n := u) hq0 with
    | inl hqu =>
      -- n = p u, q ∤ u
      obtain ⟨s, hs⟩ := hqu
      have hqu' := not_dvd_of_md hq0 hs
      obtain ⟨r1, h1⟩ := md_ne_of_not_dvd hq0 (nd_mul hq hqp hqu')
      obtain ⟨s1, h2⟩ := md_ne_of_not_dvd hq0 (nd_mul hq hqp (nd_mul hq hqp hqu'))
      have L : hk K p cp (hk K q cq a) (p * u)
          = K.add (K.add (a (q * (p * (p * u)))) K.zero) (K.mul cp (K.add (a (q * u)) K.zero)) := by
        rw [hk_mul K hp0, hk_nd K h2, hk_nd K hs]
      have Rr : hk K q cq (hk K p cp a) (p * u) = K.add (K.add (a (p * (p * (q * u)))) (K.mul cp (a (q * u)))) K.zero := by
        rw [hk_nd K h1, show q * (p * u) = p * (q * u) by lib_nat, hk_mul K hp0]
      rw [L, Rr, show q * (p * (p * u)) = p * (p * (q * u)) by lib_nat]
      lib_ring
    | inr hqu =>
      -- n = p (q w)
      generalize dv q u = w at hqu
      subst hqu
      have L1 : hk K q cq a (p * (p * (q * w))) = K.add (a (q * (q * (p * (p * w))))) (K.mul cq (a (p * (p * w)))) := by
        rw [show p * (p * (q * w)) = q * (p * (p * w)) by lib_nat, hk_mul K hq0]
      have L : hk K p cp (hk K q cq a) (p * (q * w))
          = K.add (K.add (a (q * (q * (p * (p * w))))) (K.mul cq (a (p * (p * w)))))
              (K.mul cp (K.add (a (q * (q * w))) (K.mul cq (a w)))) := by
        rw [hk_mul K hp0, L1, hk_mul K hq0]
      have R1 : hk K p cp a (q * (q * (p * w))) = K.add (a (p * (p * (q * (q * w))))) (K.mul cp (a (q * (q * w)))) := by
        rw [show q * (q * (p * w)) = p * (q * (q * w)) by lib_nat, hk_mul K hp0]
      have Rr : hk K q cq (hk K p cp a) (p * (q * w))
          = K.add (K.add (a (p * (p * (q * (q * w))))) (K.mul cp (a (q * (q * w)))))
              (K.mul cq (K.add (a (p * (p * w))) (K.mul cp (a w)))) := by
        rw [show p * (q * w) = q * (p * w) by lib_nat, hk_mul K hq0, R1, hk_mul K hp0]
      rw [L, Rr, show q * (q * (p * (p * w))) = p * (p * (q * (q * w))) by lib_nat]
      lib_ring

end LibHeckeOp

#print axioms LibHeckeOp.hk_mul
#print axioms LibHeckeOp.hk_nd
#print axioms LibHeckeOp.hk_comm

#print axioms LibHeckeOp.md_ne_of_not_dvd
#print axioms LibHeckeOp.not_dvd_of_md
#print axioms LibHeckeOp.dvd_mul_left'
#print axioms LibHeckeOp.nd_mul
#print axioms LibHeckeOp.not_dvd_prime
#print axioms LibHeckeOp.split
