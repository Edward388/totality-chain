/-
  lib/Derange.lean — T46 shared library: derangement numbers (permutations without fixed points)
  D_0 = 1, D_1 = 0, D_(n+2) = (n + 1)(D_(n+1) + D_n), their first-order recursion and the inclusion–exclusion formula,
  stated in every commutative ring through castN.
    der, der_succ   D_(n+1) = (n + 1) D_n + (−1)^(n+1)
    pf, pf_succ     pf n k = (k + 1)(k + 2) ⋯ n  (= n!/k! for k ≤ n);  pf (n + 1) k = (n + 1) pf n k for k ≤ n
    altS, altS_succ, der_incl   D_n = Σ_(k ≤ n) (−1)^k n!/k!
    fact, der_le_fact   D_n ≤ n!
    der_table       D_0, …, D_8 = 1, 0, 1, 2, 9, 44, 265, 1854, 14833
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RingTac
import lib.Ring
import lib.Semi

namespace LibDerange
open DetChain LibRing

def der : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n + 2 => (n + 1) * (der (n + 1) + der n)

/-- (k + 1)(k + 2) ⋯ n, and 1 when n ≤ k. -/
def pf : Nat → Nat → Nat
  | 0, _ => 1
  | n + 1, k => match Nat.ble k n with
    | true => (n + 1) * pf n k
    | false => 1

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

section
variable {R : Type} (K : CRing R)

theorem castN_add (a : Nat) : ∀ b, castN K (a + b) = K.add (castN K a) (castN K b)
  | 0 => by show castN K a = K.add (castN K a) K.zero; lib_ring
  | b + 1 => by
    show K.add K.one (castN K (a + b)) = K.add (castN K a) (K.add K.one (castN K b))
    rw [castN_add a b]; lib_ring

theorem castN_mul (a : Nat) : ∀ b, castN K (a * b) = K.mul (castN K a) (castN K b)
  | 0 => by show K.zero = K.mul (castN K a) K.zero; lib_ring
  | b + 1 => by
    show castN K (a * b + a) = K.mul (castN K a) (K.add K.one (castN K b))
    rw [castN_add, castN_mul a b]; lib_ring

/-- (−1)^k. -/
def sg (k : Nat) : R := pw K (K.neg K.one) k

theorem der_succ2 : ∀ n, And
    (castN K (der (n + 1)) = K.add (K.mul (castN K (n + 1)) (castN K (der n))) (sg K (n + 1)))
    (castN K (der (n + 2)) = K.add (K.mul (castN K (n + 2)) (castN K (der (n + 1)))) (sg K (n + 2)))
  | 0 => ⟨by show K.zero = K.add (K.mul (K.add K.one K.zero) (K.add K.one K.zero)) (K.mul K.one (K.neg K.one)); lib_ring,
      by show castN K 1 = K.add (K.mul (castN K 2) K.zero) (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one))
         show K.add K.one K.zero = K.add (K.mul (K.add K.one (K.add K.one K.zero)) K.zero) (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one))
         lib_ring⟩
  | n + 1 => by
    have ih := der_succ2 n
    refine ⟨ih.2, ?_⟩
    show castN K ((n + 2) * (der (n + 2) + der (n + 1))) = _
    rw [castN_mul K (n + 2), castN_add K (der (n + 2)) (der (n + 1)), ih.2]
    have e3 : castN K (n + 3) = K.add K.one (castN K (n + 2)) := rfl
    have es : sg K (n + 3) = K.mul (sg K (n + 2)) (K.neg K.one) := rfl
    rw [e3, es]
    generalize castN K (n + 2) = c; generalize castN K (der (n + 1)) = d; generalize sg K (n + 2) = s
    lib_ring

/-- **D_(n+1) = (n + 1) D_n + (−1)^(n+1).** -/
theorem der_succ (n : Nat) : castN K (der (n + 1)) = K.add (K.mul (castN K (n + 1)) (castN K (der n))) (sg K (n + 1)) :=
  (der_succ2 K n).1

/-- Σ_(k < m) (−1)^k pf n k. -/
def altS (n : Nat) : Nat → R
  | 0 => K.zero
  | m + 1 => K.add (altS n m) (K.mul (sg K m) (castN K (pf n m)))
end

theorem ble_true : ∀ k n : Nat, k ≤ n → Nat.ble k n = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | k + 1, n + 1, h => ble_true k n (Nat.le_of_succ_le_succ h)

theorem ble_false : ∀ n : Nat, Nat.ble (n + 1) n = false
  | 0 => rfl
  | n + 1 => ble_false n

theorem pf_succ (n k : Nat) (h : k ≤ n) : pf (n + 1) k = (n + 1) * pf n k := by
  show (match Nat.ble k n with | true => (n + 1) * pf n k | false => 1) = _
  rw [ble_true k n h]

theorem pf_top (n : Nat) : pf (n + 1) (n + 1) = 1 := by
  show (match Nat.ble (n + 1) n with | true => (n + 1) * pf n (n + 1) | false => 1) = 1
  rw [ble_false n]

section
variable {R : Type} (K : CRing R)

theorem altS_succ (n : Nat) : ∀ m, m ≤ n + 1 → altS K (n + 1) m = K.mul (castN K (n + 1)) (altS K n m)
  | 0, _ => by show K.zero = K.mul (castN K (n + 1)) K.zero; lib_ring
  | m + 1, h => by
    show K.add (altS K (n + 1) m) (K.mul (sg K m) (castN K (pf (n + 1) m)))
      = K.mul (castN K (n + 1)) (K.add (altS K n m) (K.mul (sg K m) (castN K (pf n m))))
    rw [altS_succ n m (Nat.le_of_succ_le h), pf_succ n m (Nat.le_of_succ_le_succ h), castN_mul]
    lib_ring

/-- **Inclusion–exclusion: D_n = Σ_(k ≤ n) (−1)^k n!/k!.** -/
theorem der_incl : ∀ n, castN K (der n) = altS K n (n + 1)
  | 0 => by show K.add K.one K.zero = K.add K.zero (K.mul K.one (K.add K.one K.zero)); lib_ring
  | n + 1 => by
    rw [der_succ, der_incl n]
    show _ = K.add (altS K (n + 1) (n + 1)) (K.mul (sg K (n + 1)) (castN K (pf (n + 1) (n + 1))))
    rw [altS_succ K n (n + 1) (Nat.le_refl _), pf_top]
    show _ = K.add _ (K.mul _ (K.add K.one K.zero))
    lib_ring
end

theorem der_le_fact2 : ∀ n, And (der n ≤ fact n) (der (n + 1) ≤ fact (n + 1))
  | 0 => ⟨Nat.le_refl 1, Nat.zero_le _⟩
  | n + 1 => by
    have ih := der_le_fact2 n
    refine ⟨ih.2, ?_⟩
    show (n + 1) * (der (n + 1) + der n) ≤ (n + 1 + 1) * fact (n + 1)
    have h1 : (n + 1) * (der (n + 1) + der n) ≤ (n + 1) * (fact (n + 1) + fact n) :=
      Nat.mul_le_mul (Nat.le_refl _) (Nat.add_le_add ih.2 ih.1)
    have e : (n + 1) * (fact (n + 1) + fact n) = (n + 1 + 1) * fact (n + 1) := by
      show (n + 1) * ((n + 1) * fact n + fact n) = (n + 1 + 1) * ((n + 1) * fact n)
      generalize fact n = F; lib_nat
    rw [← e]; exact h1

/-- **D_n ≤ n!.** -/
theorem der_le_fact (n : Nat) : der n ≤ fact n := (der_le_fact2 n).1

/-- **D_0, …, D_8.** -/
theorem der_table : (List.range 9).map der = [1, 0, 1, 2, 9, 44, 265, 1854, 14833] := rfl

end LibDerange

#print axioms LibDerange.castN_add
#print axioms LibDerange.castN_mul
#print axioms LibDerange.der_succ2
#print axioms LibDerange.der_succ
#print axioms LibDerange.ble_true
#print axioms LibDerange.ble_false
#print axioms LibDerange.pf_succ
#print axioms LibDerange.pf_top
#print axioms LibDerange.altS_succ
#print axioms LibDerange.der_incl
#print axioms LibDerange.der_le_fact2
#print axioms LibDerange.der_le_fact
#print axioms LibDerange.der_table
