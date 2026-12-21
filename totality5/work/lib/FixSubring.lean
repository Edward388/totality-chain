/-
  lib/FixSubring.lean — T46 shared library: in a ring of characteristic p the elements fixed by the iterated
  Frobenius a ↦ a^(p^e) form a subring containing the prime field (the finite field F_(p^e) when it exists).
    fre_add, fre_mul, fre_neg     a ↦ a^(p^e) is additive, multiplicative and odd
    Fix e a                       a^(p^e) = a
    fix_add, fix_mul, fix_neg, fix_zero, fix_one, fix_castN, fix_sub     closure
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtFrobZ

namespace LibFixSubring
open DetChain LibRing

variable {R : Type} (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
theorem fre_add (a b : R) : ∀ e : Nat,
    pw K (K.add a b) ((k + 1) ^ e) = K.add (pw K a ((k + 1) ^ e)) (pw K b ((k + 1) ^ e))
  | 0 => by
    rw [show (k + 1) ^ 0 = 1 from rfl, LibPtFrobRoot.pw_one, LibPtFrobRoot.pw_one, LibPtFrobRoot.pw_one]
  | e + 1 => by
    rw [show (k + 1) ^ (e + 1) = (k + 1) ^ e * (k + 1) from rfl, LibEuler.pw_mul_r, LibEuler.pw_mul_r,
      LibEuler.pw_mul_r, fre_add a b e, LibFrob.frob_add K k hp hc]

theorem fre_mul (a b : R) (n : Nat) : pw K (K.mul a b) n = K.mul (pw K a n) (pw K b n) :=
  LibEuler.mul_pw_r K a b n

include hp hc in
theorem fre_neg (a : R) : ∀ e : Nat, pw K (K.neg a) ((k + 1) ^ e) = K.neg (pw K a ((k + 1) ^ e))
  | 0 => by rw [show (k + 1) ^ 0 = 1 from rfl, LibPtFrobRoot.pw_one, LibPtFrobRoot.pw_one]
  | e + 1 => by
    rw [show (k + 1) ^ (e + 1) = (k + 1) ^ e * (k + 1) from rfl, LibEuler.pw_mul_r, LibEuler.pw_mul_r,
      fre_neg a e, LibPtFrob.frob_neg K k hp hc]

/-- a is fixed by the e-th iterate of the Frobenius. -/
def Fix (e : Nat) (a : R) : Prop := pw K a ((k + 1) ^ e) = a

include hp hc in
theorem fix_add (e : Nat) (a b : R) (ha : Fix K k e a) (hb : Fix K k e b) : Fix K k e (K.add a b) := by
  show pw K _ _ = _; rw [fre_add K k hp hc, ha, hb]

theorem fix_mul (e : Nat) (a b : R) (ha : Fix K k e a) (hb : Fix K k e b) : Fix K k e (K.mul a b) := by
  show pw K _ _ = _; rw [fre_mul, ha, hb]

include hp hc in
theorem fix_neg (e : Nat) (a : R) (ha : Fix K k e a) : Fix K k e (K.neg a) := by
  show pw K _ _ = _; rw [fre_neg K k hp hc, ha]

include hp hc in
theorem fix_sub (e : Nat) (a b : R) (ha : Fix K k e a) (hb : Fix K k e b) : Fix K k e (sub K a b) :=
  fix_add K k hp hc e a (K.neg b) ha (fix_neg K k hp hc e b hb)

theorem fix_one (e : Nat) : Fix K k e K.one := by
  show pw K K.one _ = K.one
  have : ∀ n, pw K K.one n = K.one := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => show K.mul (pw K K.one n) K.one = K.one; rw [ih]; lib_ring
  exact this _

theorem pos_pow : ∀ e : Nat, ∃ m, (k + 1) ^ e = m + 1
  | 0 => ⟨0, rfl⟩
  | e + 1 => by
    obtain ⟨m, hm⟩ := pos_pow e
    exact ⟨m * (k + 1) + k, by rw [show (k + 1) ^ (e + 1) = (k + 1) ^ e * (k + 1) from rfl, hm]; lib_nat⟩

theorem fix_zero (e : Nat) : Fix K k e K.zero := by
  obtain ⟨m, hm⟩ := pos_pow k e
  show pw K K.zero _ = K.zero
  rw [hm]; show K.mul (pw K K.zero m) K.zero = K.zero; generalize pw K K.zero m = u; lib_ring

include hp hc in
theorem fix_castN (e : Nat) : ∀ n : Nat, Fix K k e (castN K n)
  | 0 => fix_zero K k e
  | n + 1 => fix_add K k hp hc e K.one (castN K n) (fix_one K k e) (fix_castN e n)

end LibFixSubring

#print axioms LibFixSubring.fre_add
#print axioms LibFixSubring.fre_mul
#print axioms LibFixSubring.fre_neg
#print axioms LibFixSubring.fix_add
#print axioms LibFixSubring.fix_mul
#print axioms LibFixSubring.fix_neg
#print axioms LibFixSubring.fix_sub
#print axioms LibFixSubring.fix_one
#print axioms LibFixSubring.pos_pow
#print axioms LibFixSubring.fix_zero
#print axioms LibFixSubring.fix_castN
