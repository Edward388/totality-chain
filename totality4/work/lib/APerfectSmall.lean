/-
  lib/APerfectSmall.lean — T46 shared library (for agent1/agent2 (which numbers of simple shape are perfect)):
    pp_not_perfect      p prime:  σ(p^e) ≠ 2 p^e
    pq_eq_one           P Q + P + Q = 1  ⇒  (P, Q) = (0, 1) or (1, 0)
    semiprime_perfect   p ≠ q primes, σ(p q) = 2 p q  ⇒  {p, q} = {2, 3}
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.APerfectExp

namespace LibAPerfectSmall
open DetChain LibInt LibARSPos LibAFusionCount

theorem pp_not_perfect {p : Nat} (hp : LibPrimePow.Prime p) (e : Nat) :
    LibDivFun.sig intR 1 (p ^ e) ≠ 2 * ((p ^ e : Nat) : Int) := fun h => by
  obtain ⟨R, ⟨N, hN⟩, e1⟩ := LibADeficient.deficient_pp hp e
  rw [h, hN] at e1
  have e2 : ((1 + N : Nat) : Int) = 0 := by
    show (1 : Int) + (N : Int) = 0
    generalize ((p ^ e : Nat) : Int) = X at e1; generalize (N : Int) = M at e1 ⊢
    have : 1 + M = (2 * X + 1 + M) - 2 * X := by lib_int
    rw [this, e1]; lib_int
  exact LibASigmaPrime.ne_zero_sum (Nat.le_refl 1) (Int.ofNat.inj e2)

theorem pq_eq_one : ∀ P Q : Nat, P * Q + P + Q = 1 → (P = 0 ∧ Q = 1) ∨ (P = 1 ∧ Q = 0)
  | 0, 0, h => Nat.noConfusion h
  | 0, Q + 1, h => by
    have e : 0 * (Q + 1) + 0 + (Q + 1) = Q + 1 := by generalize Q = U; lib_nat
    have h' : Q + 1 = 0 + 1 := e.symm.trans h
    exact Or.inl ⟨rfl, by rw [Nat.succ.inj h']⟩
  | P + 1, 0, h => by
    have e : (P + 1) * 0 + (P + 1) + 0 = P + 1 := by generalize P = U; lib_nat
    have h' : P + 1 = 0 + 1 := e.symm.trans h
    exact Or.inr ⟨by rw [Nat.succ.inj h'], rfl⟩
  | P + 1, Q + 1, h => by
    have e : (P + 1) * (Q + 1) + (P + 1) + (Q + 1) = Nat.succ (Nat.succ (P * Q + P + Q + P + Q + 1)) := by
      generalize P = U; generalize Q = V; lib_nat
    have h' : Nat.succ (Nat.succ (P * Q + P + Q + P + Q + 1)) = Nat.succ 0 := e.symm.trans h
    exact Nat.noConfusion (Nat.succ.inj h')

/-- **The only perfect product of two distinct primes is 6.** -/
theorem semiprime_perfect {p q : Nat} (hp : LibPrimePow.Prime p) (hq : LibPrimePow.Prime q) (hpq : p ≠ q)
    (h : LibDivFun.sig intR 1 (p * q) = 2 * ((p * q : Nat) : Int)) : (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2) := by
  have hs := LibATwoPrimes.sigk_two hp hq hpq 1 1 1
  rw [LibASym2Prime.pow_one', LibASym2Prime.pow_one'] at hs
  rw [hs] at h
  obtain ⟨P, hP⟩ := Nat.le.dest hp.1
  obtain ⟨Q, hQ⟩ := Nat.le.dest hq.1
  have hP' : p = P + 2 := by rw [← hP, Nat.add_comm]
  have hQ' : q = Q + 2 := by rw [← hQ, Nat.add_comm]
  have hI : ((P * Q + P + Q : Nat) : Int) = ((1 : Nat) : Int) := by
    have h2 : (1 + (p : Int) * 1) * (1 + (q : Int) * 1) = 2 * ((p : Int) * (q : Int)) := h
    rw [hP', hQ'] at h2
    show (P : Int) * (Q : Int) + (P : Int) + (Q : Int) = 1
    have h3 : (1 + ((P : Int) + 2) * 1) * (1 + ((Q : Int) + 2) * 1) = 2 * (((P : Int) + 2) * ((Q : Int) + 2)) := h2
    generalize (P : Int) = X at h3 ⊢; generalize (Q : Int) = Y at h3 ⊢
    have : X * Y + X + Y = 2 * ((X + 2) * (Y + 2)) - (1 + (X + 2) * 1) * (1 + (Y + 2) * 1) + 1 := by lib_int
    rw [this, ← h3]; lib_int
  cases pq_eq_one P Q (Int.ofNat.inj hI) with
  | inl h0 => exact Or.inl ⟨by rw [hP', h0.1], by rw [hQ', h0.2]⟩
  | inr h0 => exact Or.inr ⟨by rw [hP', h0.1], by rw [hQ', h0.2]⟩

end LibAPerfectSmall

#print axioms LibAPerfectSmall.pp_not_perfect
#print axioms LibAPerfectSmall.pq_eq_one
#print axioms LibAPerfectSmall.semiprime_perfect
