/-
  lib/acc/AccMagParam.lean — T46 shared library, P vs NP cell 5' (work/PNP_MAG.md, path 2 "mag_param"): the parameter
  window of MMW19 Theorem 1.1 for ACC0 in exponent form. Inputs N = 2^n, circuit size s = 2^q, query length
  ℓ = 2^(2q) (ℓ ≥ s^2), Σ3SAT formula size ℓ^k (what NP ⊆ ACC0 gives). The plugged formula has size
  N·s^2·ℓ^k = 2^(n + (2 + 2k)·q).
    pw2_mul, pw2_le, pw2_lt      (2^a)^e = 2^(a·e) and monotonicity
    plug_fit                     e·(2 + 2k)·q ≤ n  ⇒  (N·s^2·ℓ^k)^e ≤ N^(e+1)   (plug size ≤ N^(1 + 1/e): magnification works)
    shannon_big                  n·(e + 1) < 2^(2q)  ⇒  N^(e+1) < 2^ℓ            (the Shannon translation of one oracle
                                                                                    gate, factor 2^ℓ, is beyond N^(1+e))
    mag_param                    both at once: inside the window n·(e+1) < 2^(2q), e·(2+2k)·q ≤ n the magnification
                                 size fits and the oracle-to-formula translation of AccMagDnf2 is super-polynomial
    window_at                    the window is nonempty: q = 2·L, n = e·(2+2k)·2·L, with 2^(4L) > n·(e+1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagMMW

namespace LibAccMagParam

theorem pw2_add (a : Nat) : ∀ b, 2 ^ (a + b) = 2 ^ a * 2 ^ b
  | 0 => (Nat.mul_one _).symm
  | b + 1 => by
    show 2 ^ (a + b) * 2 = 2 ^ a * (2 ^ b * 2)
    rw [pw2_add a b]; generalize 2 ^ a = x; generalize 2 ^ b = y; lib_nat

theorem pw2_mul (a : Nat) : ∀ e, (2 ^ a) ^ e = 2 ^ (a * e)
  | 0 => rfl
  | e + 1 => by
    show (2 ^ a) ^ e * 2 ^ a = 2 ^ (a * (e + 1))
    rw [pw2_mul a e, ← pw2_add]
    exact congrArg (2 ^ ·) (Nat.mul_succ a e).symm

theorem one_le_pw2 : ∀ c : Nat, 1 ≤ 2 ^ c
  | 0 => Nat.le_refl 1
  | c + 1 => Nat.le_trans (one_le_pw2 c) (by show 2 ^ c ≤ 2 ^ c * 2; rw [Nat.mul_two]; exact Nat.le_add_right _ _)

theorem pw2_le {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  match Nat.le.dest h with
  | ⟨c, hc⟩ => by
    rw [← hc, pw2_add]
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (one_le_pw2 c))

theorem pw2_lt : ∀ m : Nat, m < 2 ^ m
  | 0 => Nat.zero_lt_one
  | m + 1 => by
    show m + 1 < 2 ^ m * 2
    have h := pw2_lt m
    exact Nat.lt_of_lt_of_le (Nat.succ_lt_succ h) (by
      show 2 ^ m + 1 ≤ 2 ^ m * 2
      rw [Nat.mul_two]; exact Nat.add_le_add_left (one_le_pw2 m) _)

/-- **The plugged size fits N^(1 + 1/e).** -/
theorem plug_fit (n q k e : Nat) (h : e * ((2 + 2 * k) * q) ≤ n) :
    (2 ^ (n + (2 + 2 * k) * q)) ^ e ≤ (2 ^ n) ^ (e + 1) := by
  rw [pw2_mul, pw2_mul]
  apply pw2_le
  show (n + (2 + 2 * k) * q) * e ≤ n * (e + 1)
  have e1 : (n + (2 + 2 * k) * q) * e = n * e + e * ((2 + 2 * k) * q) := by
    generalize (2 + 2 * k) * q = t; lib_nat
  have e2 : n * (e + 1) = n * e + n := by lib_nat
  rw [e1, e2]; exact Nat.add_le_add_left h _

/-- **The Shannon factor 2^ℓ is beyond N^(e+1).** -/
theorem shannon_big (n q e : Nat) (h : n * (e + 1) < 2 ^ (2 * q)) : (2 ^ n) ^ (e + 1) < 2 ^ (2 ^ (2 * q)) := by
  rw [pw2_mul]
  refine Nat.lt_of_lt_of_le ?_ (pw2_le h)
  show 2 ^ (n * (e + 1)) < 2 ^ (n * (e + 1)) * 2
  rw [Nat.mul_two]; exact Nat.lt_add_of_pos_right (one_le_pw2 _)

/-- **The parameter window of path 2.** -/
theorem mag_param (n q k e : Nat) (h1 : e * ((2 + 2 * k) * q) ≤ n) (h2 : n * (e + 1) < 2 ^ (2 * q)) :
    (2 ^ (n + (2 + 2 * k) * q)) ^ e ≤ (2 ^ n) ^ (e + 1) ∧ (2 ^ n) ^ (e + 1) < 2 ^ (2 ^ (2 * q)) :=
  ⟨plug_fit n q k e h1, shannon_big n q e h2⟩

/-- **The window is nonempty** once 2^(4L) exceeds the polynomial n·(e+1). -/
theorem window_at (k e L : Nat) (h : (e * ((2 + 2 * k) * (2 * L))) * (e + 1) < 2 ^ (2 * (2 * L))) :
    ∃ n q, e * ((2 + 2 * k) * q) ≤ n ∧ n * (e + 1) < 2 ^ (2 * q) :=
  ⟨e * ((2 + 2 * k) * (2 * L)), 2 * L, Nat.le_refl _, h⟩

end LibAccMagParam

#print axioms LibAccMagParam.pw2_add
#print axioms LibAccMagParam.pw2_mul
#print axioms LibAccMagParam.one_le_pw2
#print axioms LibAccMagParam.pw2_le
#print axioms LibAccMagParam.pw2_lt
#print axioms LibAccMagParam.plug_fit
#print axioms LibAccMagParam.shannon_big
#print axioms LibAccMagParam.mag_param
#print axioms LibAccMagParam.window_at
