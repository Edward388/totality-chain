/-
  hodge/Cyc14Inf.lean — T41 (goal G867a): infinitely many primes q ≡ 1 (mod 14), by hand in Lean 4 core.
  For N, put y = N!·14 and n = Φ₇(y) = 1 + y + … + y⁶ (Horner form phi7). A prime q ∣ n (LibPrimePow.exists_prime_dvd)
  does not divide y (n ≡ 1 mod y), so q > N and q ≠ 2, 7. In 𝔽_q (LibMod.znR) the element x = −y has Φ₁₄(x) = Φ₇(y) = 0,
  so x has order 14 (Cyc14Alg.ord14), and Fermat (LibFermat.fermat_unit) gives 14 ∣ q − 1:
    dvd_left_of_add   q ∣ a + b, q ∣ b ⇒ q ∣ a
    dvd_fct           1 ≤ d ≤ N ⇒ d ∣ N!
    cast_phi7         castN (phi7 y) = Φ₁₄(−castN y)   (any commutative ring)
    one_mod14         q prime, q ∣ phi7 y, 2 ∣ y, 7 ∣ y ⇒ q = 14m + 1
    inf_1mod14        ∀ N, ∃ prime q > N with q = 14m + 1.
  Lean 4 core plus hodge/Cyc14Alg, lib/Frob, lib/PrimePow.
-/
import hodge.Cyc14Alg
import lib.Frob
import lib.PrimePow

namespace Cyc14Inf
open DetChain LibRing LibMod LibZp Cyc14Alg

/-- Φ₇(y) in Horner form. -/
def phi7 (y : Nat) : Nat := 1 + y * (1 + y * (1 + y * (1 + y * (1 + y * (1 + y)))))

def fct : Nat → Nat
  | 0 => 1
  | n + 1 => fct n * (n + 1)

theorem dvd_left_of_add {q a b : Nat} (hq : 0 < q) (h : q ∣ a + b) (hb : q ∣ b) : q ∣ a := by
  have e := md_add hq a b
  rw [md_zero_of_dvd hq h, md_zero_of_dvd hq hb, Nat.add_zero, md_md hq] at e
  exact dvd_of_md_zero (n := q) e.symm

theorem fct_pos : ∀ N, 0 < fct N
  | 0 => Nat.lt_succ_self 0
  | N + 1 => Nat.mul_le_mul (fct_pos N) (Nat.succ_le_succ (Nat.zero_le N))

theorem dvd_fct {d : Nat} (h1 : 1 ≤ d) : ∀ N, d ≤ N → d ∣ fct N
  | 0, h => absurd (Nat.le_trans h1 h) (Nat.not_succ_le_zero 0)
  | N + 1, h => by
    cases Nat.lt_or_ge d (N + 1) with
    | inl hl => exact LibGcd.dvd_mul_right' (dvd_fct h1 N (Nat.le_of_lt_succ hl)) (N + 1)
    | inr hg => rw [Nat.le_antisymm h hg]; exact ⟨fct N, Nat.mul_comm (fct N) (N + 1)⟩

section Ring
variable {R : Type} (K : CRing R)

theorem cast_one : castN K 1 = K.one := by show K.add K.one K.zero = K.one; lib_ring

theorem cast_phi7 (y : Nat) : castN K (phi7 y) = phi14 K (K.neg (castN K y)) := by
  unfold phi7
  repeat (first | rw [LibBinom.castN_add] | rw [LibFrob.castN_mul])
  rw [cast_one]
  generalize castN K y = z
  unfold phi14; lib_ring

end Ring

theorem cast_zero_of_dvd (k m : Nat) (h : k + 1 ∣ m) : castN (znR k) m = (znR k).zero :=
  eq_zero_of_val k ((LibFermat.castN_val k m).trans (md_zero_of_dvd (LibMod.pos k) h))

theorem dvd_of_cast_zero (k m : Nat) (h : castN (znR k) m = (znR k).zero) : k + 1 ∣ m := by
  have e := LibFermat.castN_val k m
  rw [h] at e
  exact dvd_of_md_zero (n := k + 1) (e.symm.trans (zero_val k))

/-- A prime factor q of Φ₇(y), with 2 ∣ y and 7 ∣ y, is 1 mod 14. -/
theorem one_mod14 (q y : Nat) (hq : LibPrimePow.Prime q) (hqn : q ∣ phi7 y) (h2y : 2 ∣ y) (h7y : 7 ∣ y) :
    ∃ m, q = 14 * m + 1 := by
  have hq0 : 0 < q := Nat.lt_trans (Nat.lt_succ_self 0) hq.1
  -- q does not divide y
  have hny : q ∣ y → False := fun h => by
    have h1 : q ∣ 1 := dvd_left_of_add hq0 hqn
      (LibGcd.dvd_mul_right' h (1 + y * (1 + y * (1 + y * (1 + y * (1 + y))))))
    rw [LibGcd.dvd_one' h1] at hq
    exact Nat.lt_irrefl 1 hq.1
  match q, hq, hqn, hq0, hny with
  | 0, hq, _, _, _ => exact absurd hq.1 (Nat.not_succ_le_zero 1)
  | k + 1, hq, hqn, _, hny =>
    have hp : Prime1 k := hq.2
    have hn0 : castN (znR k) (phi7 y) = (znR k).zero := cast_zero_of_dvd k _ hqn
    rw [cast_phi7] at hn0
    have h2 : castN (znR k) 2 ≠ (znR k).zero := fun e =>
      hny (LibGcd.dvd_trans' (dvd_of_cast_zero k 2 e) h2y)
    have h7 : castN (znR k) 7 ≠ (znR k).zero := fun e =>
      hny (LibGcd.dvd_trans' (dvd_of_cast_zero k 7 e) h7y)
    have hx : (znR k).neg (castN (znR k) y) ≠ (znR k).zero := by
      intro e
      rw [e] at hn0
      apply h2
      have e1 : phi14 (znR k) (znR k).zero = (znR k).one := by unfold phi14; lib_ring
      rw [e1] at hn0
      show (znR k).add (znR k).one ((znR k).add (znR k).one (znR k).zero) = (znR k).zero
      rw [hn0]; lib_ring
    have hf := LibFermat.fermat_unit k hp _ hx
    have hs := LibMod.spec 14 k
    have hr : md 14 k < 14 := LibMod.md_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 0) (Nat.le_add_left 1 13)) k
    have hpr : pw (znR k) ((znR k).neg (castN (znR k) y)) (md 14 k) = (znR k).one := by
      have e : pw (znR k) ((znR k).neg (castN (znR k) y)) k
          = (znR k).mul (pw (znR k) (pw (znR k) ((znR k).neg (castN (znR k) y)) 14) (dv 14 k))
            (pw (znR k) ((znR k).neg (castN (znR k) y)) (md 14 k)) := by
        rw [← LibEuler.pw_mul_r, ← LibEuler.pw_add_r, ← hs]
      rw [e, fourteen _ _ hn0, LibFermat.pw_one] at hf
      rw [← hf]; lib_ring
    have r0 := ord14 (znR k) _ hn0 h2 h7 _ hr hpr
    refine ⟨dv 14 k, ?_⟩
    generalize dv 14 k = m at hs ⊢
    rw [r0, Nat.add_zero] at hs
    rw [hs]

/-- **Infinitely many primes are 1 mod 14.** -/
theorem inf_1mod14 (N : Nat) : ∃ q, LibPrimePow.Prime q ∧ N < q ∧ ∃ m, q = 14 * m + 1 := by
  have hn2 : 2 ≤ phi7 (fct N * 14) :=
    Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul (fct_pos N) (Nat.le_add_left 1 13))
      (Nat.le_add_right 1 _)) 1
  obtain ⟨q, hq, hqn⟩ := LibPrimePow.exists_prime_dvd _ _ (Nat.le_refl _) hn2
  have h2y : 2 ∣ fct N * 14 := ⟨fct N * 7, by lib_nat⟩
  have h7y : 7 ∣ fct N * 14 := ⟨fct N * 2, by lib_nat⟩
  refine ⟨q, hq, ?_, one_mod14 q _ hq hqn h2y h7y⟩
  cases Nat.lt_or_ge N q with
  | inl h => exact h
  | inr h =>
    have hq0 : 0 < q := Nat.lt_trans (Nat.lt_succ_self 0) hq.1
    have hy : q ∣ fct N * 14 := LibGcd.dvd_mul_right' (dvd_fct hq0 N h) 14
    have h1 : q ∣ 1 := dvd_left_of_add hq0 hqn
      (LibGcd.dvd_mul_right' hy (1 + fct N * 14 * (1 + fct N * 14 * (1 + fct N * 14 * (1 + fct N * 14 * (1 + fct N * 14))))))
    have := LibGcd.dvd_one' h1
    rw [this] at hq
    exact absurd hq.1 (Nat.lt_irrefl 1)

end Cyc14Inf

#print axioms Cyc14Inf.dvd_left_of_add
#print axioms Cyc14Inf.fct_pos
#print axioms Cyc14Inf.dvd_fct
#print axioms Cyc14Inf.cast_one
#print axioms Cyc14Inf.cast_phi7
#print axioms Cyc14Inf.cast_zero_of_dvd
#print axioms Cyc14Inf.dvd_of_cast_zero
#print axioms Cyc14Inf.one_mod14
#print axioms Cyc14Inf.inf_1mod14
