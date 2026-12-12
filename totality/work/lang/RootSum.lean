/-
  lang/RootSum — T49, cycle 827 (general ℓ, step 1; the ℓ = 11 plan's Und1 made uniform in ℓ): **the sum of the powers of a
  nontrivial n-th root of unity vanishes**, in any commutative ring without zero divisors:
    gsum         Σ_{i<n} wⁱ
    geom         (w − 1)·Σ_{i<n} wⁱ = wⁿ − 1
    root_sum     w ≠ 1, wⁿ = 1 ⇒ Σ_{i<n} wⁱ = 0
  (Quint1.r_zero is the case n = 5 in 𝔽_p.)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.HasseCM
import lib.RingTac

namespace RootSum

open Frobenius

variable {R : Type} (K : DetChain.CRing R)

/-- Σ_{i<n} wⁱ. -/
def gsum (w : R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (gsum w n) (pw K w n)

/-- **(w − 1)·Σ_{i<n} wⁱ = wⁿ − 1.** -/
theorem geom (w : R) : ∀ n : Nat, K.mul (K.add w (K.neg K.one)) (gsum K w n) = K.add (pw K w n) (K.neg K.one)
  | 0 => by
    show K.mul (K.add w (K.neg K.one)) K.zero = K.add K.one (K.neg K.one)
    lib_ring
  | n + 1 => by
    show K.mul (K.add w (K.neg K.one)) (K.add (gsum K w n) (pw K w n)) = K.add (K.mul (pw K w n) w) (K.neg K.one)
    calc K.mul (K.add w (K.neg K.one)) (K.add (gsum K w n) (pw K w n))
        = K.add (K.mul (K.add w (K.neg K.one)) (gsum K w n)) (K.mul (K.add w (K.neg K.one)) (pw K w n)) := by lib_ring
      _ = K.add (K.add (pw K w n) (K.neg K.one)) (K.mul (K.add w (K.neg K.one)) (pw K w n)) := by rw [geom w n]
      _ = K.add (K.mul (pw K w n) w) (K.neg K.one) := by lib_ring

/-- **w ≠ 1 and wⁿ = 1 force Σ_{i<n} wⁱ = 0** (no zero divisors). -/
theorem root_sum (hK : DetChain.NoZD K) (w : R) (n : Nat) (h1 : w ≠ K.one) (hn : pw K w n = K.one) : gsum K w n = K.zero := by
  have e : K.mul (K.add w (K.neg K.one)) (gsum K w n) = K.zero := by
    rw [geom K w n, hn]; lib_ring
  rcases hK _ _ e with e1 | e1
  · exact absurd (by
      calc w = K.add (K.add w (K.neg K.one)) K.one := by lib_ring
        _ = K.add K.zero K.one := by rw [e1]
        _ = K.one := by lib_ring) h1
  · exact e1

/-- a nonzero element has nonzero powers (no zero divisors). -/
theorem pw_ne_zero (hK : DetChain.NoZD K) (w : R) (hw : w ≠ K.zero) (h10 : K.one ≠ K.zero) : ∀ j : Nat, pw K w j ≠ K.zero
  | 0 => h10
  | j + 1 => fun e => by
    rcases hK _ _ (show K.mul (pw K w j) w = K.zero from e) with e1 | e1
    · exact pw_ne_zero hK w hw h10 j e1
    · exact hw e1

/-- **distinct powers**: if w^(d+1) ≠ 1 then wʲ ≠ w^(j + d + 1) (no Nat subtraction: k = j + (d + 1)). -/
theorem pow_ne (hK : DetChain.NoZD K) (w : R) (hw : w ≠ K.zero) (h10 : K.one ≠ K.zero) (j d : Nat)
    (hd : pw K w (d + 1) ≠ K.one) : pw K w j ≠ pw K w (j + (d + 1)) := fun e => by
  have e2 : K.mul (pw K w j) (K.add (pw K w (d + 1)) (K.neg K.one)) = K.zero := by
    calc K.mul (pw K w j) (K.add (pw K w (d + 1)) (K.neg K.one))
        = K.add (K.mul (pw K w j) (pw K w (d + 1))) (K.neg (pw K w j)) := by lib_ring
      _ = K.add (pw K w (j + (d + 1))) (K.neg (pw K w j)) := by rw [HasseCM.pw_add' K w j (d + 1)]
      _ = K.add (pw K w j) (K.neg (pw K w j)) := by rw [← e]
      _ = K.zero := by lib_ring
  rcases hK _ _ e2 with e3 | e3
  · exact pw_ne_zero K hK w hw h10 j e3
  · exact hd (by
      calc pw K w (d + 1) = K.add (K.add (pw K w (d + 1)) (K.neg K.one)) K.one := by lib_ring
        _ = K.add K.zero K.one := by rw [e3]
        _ = K.one := by lib_ring)

/-- membership test in a list, by a given Boolean equality (no core List.any lemmas). -/
def memB (beq : R → R → Bool) (t : R) : List R → Bool
  | [] => false
  | x :: l => beq t x || memB beq t l

/-- memB = true gives a witness. -/
theorem memB_true (beq : R → R → Bool) (hb : ∀ a b, beq a b = true → a = b) (t : R) :
    ∀ l : List R, memB beq t l = true → ∃ x, x ∈ l ∧ t = x
  | [], h => Bool.noConfusion h
  | x :: l, h => by
    cases hx : beq t x with
    | true => exact ⟨x, List.Mem.head l, hb t x hx⟩
    | false =>
      have h' : memB beq t l = true := by
        have e : memB beq t (x :: l) = (beq t x || memB beq t l) := rfl
        rw [e, hx] at h
        exact h
      obtain ⟨y, hy, ht⟩ := memB_true beq hb t l h'
      exact ⟨y, List.Mem.tail x hy, ht⟩

/-- memB = false: t differs from every element. -/
theorem memB_false (beq : R → R → Bool) (hb' : ∀ a b, a = b → beq a b = true) (t : R) :
    ∀ l : List R, memB beq t l = false → ∀ x, x ∈ l → t ≠ x
  | [], _, x, hx => nomatch hx
  | y :: l, h, x, hx => by
    cases hy : beq t y with
    | true =>
      have e : memB beq t (y :: l) = (beq t y || memB beq t l) := rfl
      rw [e, hy] at h
      exact Bool.noConfusion h
    | false =>
      have h' : memB beq t l = false := by
        have e : memB beq t (y :: l) = (beq t y || memB beq t l) := rfl
        rw [e, hy] at h
        exact h
      cases hx with
      | head _ => exact fun ht => Bool.noConfusion ((hb' t y ht).symm.trans hy)
      | tail _ hx' => exact memB_false beq hb' t l h' x hx'

end RootSum

#print axioms RootSum.geom
#print axioms RootSum.root_sum
#print axioms RootSum.pw_ne_zero
#print axioms RootSum.pow_ne
#print axioms RootSum.memB_true
#print axioms RootSum.memB_false
