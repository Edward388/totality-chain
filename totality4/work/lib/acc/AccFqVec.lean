/-
  lib/acc/AccFqVec.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, short seeds): from a seed pair (x, y)
  of a field of characteristic p to a coefficient vector in [0, p)^n. In a ring R of characteristic p = k + 1 without
  zero divisors where every element satisfies a^(p^E) = a, the trace Tr_E(y x^i) is fixed by Frobenius, hence equals
  castN r for a unique r < p (LibPtFpFix.fix_prime); coef x y i is that r, found by search. The dot product of a 0/1
  vector b with these coefficients is, in R, the trace Tr_E(y · Σ_i b_i x^i) (dot_trace); so a failed MOD p test
  (p divides the dot product) forces Tr_E(y g_b(x)) = 0 (fail_trace), which AccSmallBias counts.
    idxA, idx_spec            search for r < n with castN r = t
    coef, coef_spec           castN (coef x y i) = Tr_E(y x^i), coef < p
    vecA, gA                  coefficient vector and g_b(x) = Σ_i b_i x^(i0 + i)
    dot_trace                 castN (b · vecA) = Tr_E(y g_b(x))
    fail_trace                modB p (b · vecA) = false  ⇒  Tr_E(y g_b(x)) = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTopOne
import lib.PtFpFix
import lib.TraceFp
import lib.TraceCastFp
import lib.acc.AccRSCount

namespace LibAccFqVec
open DetChain LibRing LibMod LibCastNChar LibPtFpFix LibASFrob LibTraceFp LibAccFermatInd LibAccRSCount

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat)

/-- the last r < n with castN r = t (0 when there is none). -/
def idxA (t : R) : Nat → Nat
  | 0 => 0
  | n + 1 => cond (decide (castN K n = t)) n (idxA t n)

theorem idx_spec (t : R) : ∀ n, (∃ i, i < n ∧ t = castN K i) → castN K (idxA K t n) = t ∧ idxA K t n < n
  | 0, ⟨_, hi, _⟩ => absurd hi (Nat.not_lt_zero _)
  | n + 1, ⟨i, hi, hti⟩ => by
    show castN K (cond (decide (castN K n = t)) n (idxA K t n)) = t ∧ cond (decide (castN K n = t)) n (idxA K t n) < n + 1
    cases hd : decide (castN K n = t) with
    | true => exact ⟨of_decide_eq_true hd, Nat.lt_succ_self n⟩
    | false =>
      have hne : i ≠ n := fun e => by
        subst e
        have : decide (castN K i = t) = true := decide_eq_true hti.symm
        rw [hd] at this; exact Bool.noConfusion this
      have ih := idx_spec t n ⟨i, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) hne, hti⟩
      exact ⟨ih.1, Nat.lt_succ_of_lt ih.2⟩

/-- the coefficient Tr_E(y x^i) as a residue. -/
def coef (E : Nat) (x y : R) (i : Nat) : Nat := idxA K (trc K k (K.mul y (pw K x i)) E) (k + 1)

section
variable (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero) (hK : NoZD K) (h10 : K.one ≠ K.zero)
  (E : Nat) (hF : ∀ a : R, pw K a ((k + 1) ^ E) = a)

include hp hc hK h10 hF in
theorem coef_spec (x y : R) (i : Nat) :
    castN K (coef K k E x y i) = trc K k (K.mul y (pw K x i)) E ∧ coef K k E x y i < k + 1 := by
  have hfix := trc_fixed K k hp hc (K.mul y (pw K x i)) E (hF _)
  exact idx_spec K _ (k + 1) (fix_prime K k hp hc hK h10 _ hfix)

/-- the coefficient vector (coef i0, …, coef (i0 + n − 1)). -/
def vecA (x y : R) : Nat → Nat → List Nat
  | _, 0 => []
  | i, n + 1 => coef K k E x y i :: vecA x y (i + 1) n

/-- g_b(x) = Σ_i b_i x^(i0 + i). -/
def gA (x : R) : Nat → List Bool → R
  | _, [] => K.zero
  | i, b :: bs => K.add (cond b (pw K x i) K.zero) (gA x (i + 1) bs)

omit [DecidableEq R] in
theorem trc_zero : ∀ e, trc K k K.zero e = K.zero
  | 0 => rfl
  | e + 1 => by
    show K.add K.zero (pw K (trc K k K.zero e) (k + 1)) = K.zero
    rw [trc_zero e]
    show K.add K.zero (K.mul (pw K K.zero k) K.zero) = K.zero
    generalize pw K K.zero k = u; lib_ring

include hp hc hK h10 hF in
/-- **Dot product = trace.** -/
theorem dot_trace (x y : R) : ∀ (bs : List Bool) (i : Nat),
    castN K (dotB bs (vecA K k E x y i bs.length)) = trc K k (K.mul y (gA K x i bs)) E
  | [], _ => by
    show K.zero = trc K k (K.mul y K.zero) E
    rw [show K.mul y K.zero = K.zero by lib_ring, trc_zero]
  | b :: bs, i => by
    show castN K (cond b (coef K k E x y i) 0 + dotB bs (vecA K k E x y (i + 1) bs.length)) =
      trc K k (K.mul y (K.add (cond b (pw K x i) K.zero) (gA K x (i + 1) bs))) E
    rw [LibBinom.castN_add, dot_trace x y bs (i + 1),
      show K.mul y (K.add (cond b (pw K x i) K.zero) (gA K x (i + 1) bs)) =
        K.add (K.mul y (cond b (pw K x i) K.zero)) (K.mul y (gA K x (i + 1) bs)) by lib_ring,
      trc_add K k hp hc]
    cases b with
    | true =>
      show K.add (castN K (coef K k E x y i)) _ = K.add (trc K k (K.mul y (pw K x i)) E) _
      rw [(coef_spec K k hp hc hK h10 E hF x y i).1]
    | false =>
      show K.add K.zero _ = K.add (trc K k (K.mul y K.zero) E) _
      rw [show K.mul y K.zero = K.zero by lib_ring, trc_zero]

include hp hc hK h10 hF in
/-- **A failed MOD p test gives trace 0.** -/
theorem fail_trace (x y : R) (bs : List Bool) (h : modB (k + 1) (dotB bs (vecA K k E x y 0 bs.length)) = false) :
    trc K k (K.mul y (gA K x 0 bs)) E = K.zero := by
  rw [← dot_trace K k hp hc hK h10 E hF x y bs 0, castN_md K k hc]
  revert h
  unfold modB
  cases md (k + 1) (dotB bs (vecA K k E x y 0 bs.length)) with
  | zero => intro _; rfl
  | succ _ => intro h; exact Bool.noConfusion h

end

end LibAccFqVec

#print axioms LibAccFqVec.idx_spec
#print axioms LibAccFqVec.coef_spec
#print axioms LibAccFqVec.trc_zero
#print axioms LibAccFqVec.dot_trace
#print axioms LibAccFqVec.fail_trace
