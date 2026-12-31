/-
  lib/Pow2Ord.lean — T46 shared library, cycle 671 (G506): 2-power order (any commutative ring).

    parity     ∀ N, ∃ a, N = a + a ∨ N = a + a + 1  (Nat, without axioms)
    pw_m1_even (−1)^{a+a} = 1
    ord2       1 + 1 ≠ 0, x^{2^j} = −1, x^N = 1 ⇒ ∃ c, N = 2^{j+1}·c
  lib version of agent1 lang/Two2.ord2 (LibRing.pw, core Nat only).
  Lean 4 core only, no axioms.
-/
import lib.LucasLehmer

namespace LibPow2Ord
open DetChain LibRing LibLucasDbl

variable {R : Type} (K : CRing R)

theorem parity : ∀ N : Nat, ∃ a, N = a + a ∨ N = a + a + 1
  | 0 => ⟨0, Or.inl rfl⟩
  | N + 1 => by
    obtain ⟨a, h | h⟩ := parity N
    · exact ⟨a, Or.inr (by rw [h])⟩
    · exact ⟨a + 1, Or.inl (by rw [h]; show Nat.succ (Nat.succ (a + a)) = Nat.succ (Nat.succ a + a); rw [Nat.succ_add])⟩

theorem pw_m1_even (a : Nat) : pw K (K.neg K.one) (a + a) = K.one := by
  rw [pw_add' K, ← mul_pw', show K.mul (K.neg K.one) (K.neg K.one) = K.one by lib_ring, LibFermat.pw_one]

/-- Odd N is impossible. -/
theorem not_odd (h2 : K.add K.one K.one ≠ K.zero) (j : Nat) (z : R) (a : Nat)
    (hz : pw K z (2 ^ j) = K.neg K.one) (hN : pw K z (a + a + 1) = K.one) : False := by
  have e1 : pw K (pw K z (a + a + 1)) (2 ^ j) = K.one := by rw [hN, LibFermat.pw_one]
  rw [← LibLucasFrob.pw_mul', Nat.mul_comm, LibLucasFrob.pw_mul', hz] at e1
  have e2 : pw K (K.neg K.one) (a + a + 1) = K.neg K.one := by
    show K.mul (pw K (K.neg K.one) (a + a)) (K.neg K.one) = _; rw [pw_m1_even]; lib_ring
  rw [e2] at e1
  exact h2 (by calc K.add K.one K.one = K.add K.one (K.neg (K.neg K.one)) := by lib_ring
                  _ = K.zero := by rw [e1]; lib_ring)

theorem ord2 (h2 : K.add K.one K.one ≠ K.zero) : ∀ (j : Nat) (z : R) (N : Nat),
    pw K z (2 ^ j) = K.neg K.one → pw K z N = K.one → ∃ c, N = 2 ^ (j + 1) * c
  | 0, z, N, hz, hN => by
    obtain ⟨a, ha | ha⟩ := parity N
    · exact ⟨a, by rw [ha]; show a + a = 2 * a; rw [Nat.two_mul]⟩
    · rw [ha] at hN; exact (not_odd K h2 0 z a hz hN).elim
  | j + 1, z, N, hz, hN => by
    obtain ⟨a, ha | ha⟩ := parity N
    · have hz' : pw K (pw K z 2) (2 ^ j) = K.neg K.one := by
        rw [← LibLucasFrob.pw_mul', Nat.mul_comm]; exact hz
      have hN' : pw K (pw K z 2) a = K.one := by
        rw [← LibLucasFrob.pw_mul', Nat.two_mul, ← ha]; exact hN
      obtain ⟨c, hc⟩ := ord2 h2 j (pw K z 2) a hz' hN'
      exact ⟨c, by rw [ha, hc]; show 2 ^ (j + 1) * c + 2 ^ (j + 1) * c = (2 ^ (j + 1) * 2) * c; rw [Nat.mul_comm (2 ^ (j + 1) * 2) c, Nat.mul_two, Nat.mul_add, Nat.mul_comm c]⟩
    · rw [ha] at hN; exact (not_odd K h2 (j + 1) z a hz hN).elim

end LibPow2Ord

#print axioms LibPow2Ord.parity
#print axioms LibPow2Ord.ord2

#print axioms LibPow2Ord.pw_m1_even
#print axioms LibPow2Ord.not_odd
