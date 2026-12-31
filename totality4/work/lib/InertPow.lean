/-
  lib/InertPow.lean — T46 shared library (G2376, G2377, for agent1 T48 (CM forms) and agent2): elements of
  norm pⁿ in O = ℤ[θ] (θ² = θ − K, K ≥ 2) for inert and ramified p.
    inert_pow   −(4K − 1) not a square mod p:  N(β) = p^(2j+1) is impossible,  N(β) = p^(2j) ⇒ β = (±pʲ, 0)
    pw_add, pw_neg, mul_neg_left   πⁱπʲ = π^(i+j),  (−π)ʲ = ±πʲ
    ram_pow     d = 4K − 1 prime:  N(β) = dⁿ ⇒ β = ±(−1 + 2θ)ⁿ     ((−1 + 2θ)² = −d, conjugate = −(−1 + 2θ))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PowCover

namespace LibInertPow
open LibInt LibGcd LibNormPiA LibNormCS LibPrimeRepUnique LibNormClassify LibPiDvd LibPowCover LibSqrtOfRep LibInertDvd

/-- p ∣ N(u, v) for inert p: u = pa, v = pb, N(u, v) = p²·N(a, b). -/
theorem strip {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h1 : 1 < p) (K u v : Int)
    (hno : ¬ ∃ s : Int, IDv (p : Int) (s * s + (4 * K - 1))) (hd : IDv (p : Int) (N K u v)) :
    ∃ a b : Int, u = (p : Int) * a ∧ v = (p : Int) * b ∧ N K u v = (p : Int) * ((p : Int) * N K a b) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := inert_dvd hP h1 K u v hno hd
  exact ⟨a, b, ha, hb, by rw [ha, hb]; unfold N; lib_int⟩

/-- **Inert pⁿ**: odd exponents impossible, even exponents give (±pʲ, 0). -/
theorem inert_pow (k : Nat) {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h1 : 1 < p)
    (hno : ¬ ∃ s : Int, IDv (p : Int) (s * s + (4 * ((k + 2 : Nat) : Int) - 1))) :
    ∀ (j : Nat) (u v : Int),
      (N ((k + 2 : Nat) : Int) u v = powI (p : Int) (2 * j + 1) → False) ∧
      (N ((k + 2 : Nat) : Int) u v = powI (p : Int) (2 * j) →
        (u = powI (p : Int) j ∧ v = 0) ∨ (u = -powI (p : Int) j ∧ v = 0))
  | 0, u, v => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' : N ((k + 2 : Nat) : Int) u v = (p : Int) * 1 := h
      obtain ⟨a, b, _, _, e⟩ := strip hP h1 _ u v hno ⟨1, h'⟩
      have e2 : (p : Int) * ((p : Int) * N ((k + 2 : Nat) : Int) a b) = (p : Int) := by
        rw [← e, h']; lib_int
      have en := congrArg Int.natAbs e2
      rw [natAbs_mul, natAbs_mul] at en
      exact no_sq_dvd h1 _ en
    · obtain ⟨hv, hu⟩ := LibUnitGen.unit_gen k u v h
      cases hu with
      | inl e => exact Or.inl ⟨e, hv⟩
      | inr e => exact Or.inr ⟨e, hv⟩
  | j + 1, u, v => by
    have ih := inert_pow k hP h1 hno j
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' : N ((k + 2 : Nat) : Int) u v = (p : Int) * ((p : Int) * powI (p : Int) (2 * j + 1)) := h
      obtain ⟨a, b, _, _, e⟩ := strip hP h1 _ u v hno ⟨_, h'⟩
      rw [h'] at e
      exact (ih a b).1 (cancel_p h1 (cancel_p h1 e)).symm
    · have h' : N ((k + 2 : Nat) : Int) u v = (p : Int) * ((p : Int) * powI (p : Int) (2 * j)) := h
      obtain ⟨a, b, ha, hb, e⟩ := strip hP h1 _ u v hno ⟨_, h'⟩
      rw [h'] at e
      have hab := (ih a b).2 (cancel_p h1 (cancel_p h1 e)).symm
      have hv : v = 0 := by
        rw [hb]; cases hab with
        | inl h2 => rw [h2.2]; lib_int
        | inr h2 => rw [h2.2]; lib_int
      cases hab with
      | inl h2 => exact Or.inl ⟨by rw [ha, h2.1]; rfl, hv⟩
      | inr h2 => exact Or.inr ⟨by rw [ha, h2.1]; show _ = -((p : Int) * powI (p : Int) j); lib_int, hv⟩

theorem mul_neg_left (K : Int) (a b : Int × Int) : mul K (neg a) b = neg (mul K a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_neg' : ∀ a : Int × Int, neg (neg a) = a
  | (a1, a2) => by
    show ((-(-a1), -(-a2)) : Int × Int) = (a1, a2); exact pair_eq (by lib_int) (by lib_int)

theorem pw_add (K : Int) (a : Int × Int) : ∀ i j : Nat, mul K (pw K a i) (pw K a j) = pw K a (i + j)
  | 0, j => by
    show mul K (1, 0) (pw K a j) = pw K a (0 + j)
    rw [mul_comm, mul_one, Nat.zero_add]
  | i + 1, j => by
    show mul K (mul K a (pw K a i)) (pw K a j) = pw K a (i + 1 + j)
    rw [← mul_assoc, pw_add K a i j, show i + 1 + j = (i + j) + 1 by lib_nat]; rfl

theorem pw_neg (K : Int) (a : Int × Int) : ∀ j : Nat, pw K (neg a) j = pw K a j ∨ pw K (neg a) j = neg (pw K a j)
  | 0 => Or.inl rfl
  | j + 1 => by
    show mul K (neg a) (pw K (neg a) j) = mul K a (pw K a j) ∨ mul K (neg a) (pw K (neg a) j) = neg (mul K a (pw K a j))
    cases pw_neg K a j with
    | inl h => exact Or.inr (by rw [h, mul_neg_left])
    | inr h => exact Or.inl (by rw [h, mul_neg_left, mul_neg, neg_neg'])

/-- **Ramified d = 4K − 1 prime**: N(β) = dⁿ ⇒ β = ±(−1 + 2θ)ⁿ. -/
theorem ram_pow (k : Nat) (hP : ∀ d, d ∣ 4 * k + 7 → d = 1 ∨ d = 4 * k + 7) (n : Nat) (β : Int × Int)
    (h : Nm ((k + 2 : Nat) : Int) β = powI ((4 * k + 7 : Nat) : Int) n) :
    β = pw ((k + 2 : Nat) : Int) (-1, 2) n ∨ β = neg (pw ((k + 2 : Nat) : Int) (-1, 2) n) := by
  have h1 : 1 < 4 * k + 7 := Nat.lt_of_lt_of_le (by decide : 1 < 7) (Nat.le_add_left 7 (4 * k))
  have h0 : Nm ((k + 2 : Nat) : Int) (-1, 2) = ((4 * k + 7 : Nat) : Int) := by
    show N _ (-1) 2 = _
    unfold N; show (-1) * (-1) + (-1) * 2 + ((k : Int) + 2) * (2 * 2) = 4 * (k : Int) + 7; lib_int
  have hc : cj ((-1, 2) : Int × Int) = neg (-1, 2) := by
    show ((-1 + 2, -2) : Int × Int) = (-(-1), -2); exact pair_eq (by lib_int) rfl
  obtain ⟨i, j, hij, hβ⟩ := cover k hP h1 (-1, 2) h0 n β h
  rw [hc] at hβ
  have key : mul ((k + 2 : Nat) : Int) (pw ((k + 2 : Nat) : Int) (-1, 2) i) (pw ((k + 2 : Nat) : Int) (neg (-1, 2)) j)
      = pw ((k + 2 : Nat) : Int) (-1, 2) n ∨
      mul ((k + 2 : Nat) : Int) (pw ((k + 2 : Nat) : Int) (-1, 2) i) (pw ((k + 2 : Nat) : Int) (neg (-1, 2)) j)
      = neg (pw ((k + 2 : Nat) : Int) (-1, 2) n) := by
    rw [← hij]
    cases pw_neg ((k + 2 : Nat) : Int) (-1, 2) j with
    | inl e => exact Or.inl (by rw [e, pw_add])
    | inr e => exact Or.inr (by rw [e, mul_neg, pw_add])
  cases hβ with
  | inl e => rw [e]; exact key
  | inr e =>
    rw [e]
    cases key with
    | inl e2 => exact Or.inr (by rw [e2])
    | inr e2 => exact Or.inl (by rw [e2, neg_neg'])

end LibInertPow

#print axioms LibInertPow.strip
#print axioms LibInertPow.inert_pow
#print axioms LibInertPow.mul_neg_left
#print axioms LibInertPow.pw_add
#print axioms LibInertPow.pw_neg
#print axioms LibInertPow.ram_pow

#print axioms LibInertPow.neg_neg'
