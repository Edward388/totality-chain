/-
  lib/acc/AccClosedField.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, B3 closed form): the choices of
  the short-seed theorem made explicit. For every prime p = k + 1 and f ≥ 1 there is a finite field of size p^f
  (ff_any, from LibFixFD.exact_ff / exact_ff2). With N = p^(e+1) > 4B and Fw = B N + N p^e, 4 Fw ≤ 3 N^2 (fw_bound),
  so t = 3 · depth X rounds give X · Fw^t < (N^2)^t (t_choice); and j = depth (depth (2 S)) gives
  2 S ≤ sqNat p j with 2^j ≤ 2 D + 1 and 3^j ≤ (2 D + 1)^2, D = depth (2 S) (j_choice).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccClosedArith
import lib.FixFD

namespace LibAccClosedField
open LibMod LibKumTower LibKumTowerList LibAccClosedArith LibAccFqLayer LibAccB3Cube LibAccUnionL LibAccAmpDepth
  LibAccEvalI

theorem odd_k (k : Nat) (hp : LibZp.Prime1 (k + 2)) : ∃ m, k + 2 = LibEulerCrit.k m := by
  have s := spec 2 (k + 3)
  have hr := md_lt (n := 2) (by decide) (k + 3)
  generalize dv 2 (k + 3) = q at s
  generalize md 2 (k + 3) = r at s hr
  match r, hr with
  | 0, _ =>
    have hd : 2 ∣ k + 3 := ⟨q, by rw [s]; lib_nat⟩
    cases hp 2 hd with
    | inl e => exact absurd e (by decide)
    | inr e =>
      have e' : k + 1 = 0 := Nat.succ.inj (Nat.succ.inj e).symm
      exact nomatch e'
  | 1, _ =>
    match q, s with
    | 0, s =>
      have e' : k + 2 = 0 := Nat.succ.inj s
      exact nomatch e'
    | m + 1, s => exact ⟨m, Nat.succ.inj s⟩
  | r + 2, hr => exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hr)) (Nat.not_lt_zero r)

/-- **A finite field of size p^f for every prime p and f ≥ 1.** -/
theorem ff_any (k : Nat) (hk1 : 1 ≤ k) (hp : LibZp.Prime1 k) (f : Nat) (hf : 1 ≤ f) :
    ∃ T : Type, ∃ G : FFData T, G.p1 = k ∧ usz G + 1 = (k + 1) ^ f :=
  match k, hk1, hp with
  | 1, _, _ => LibFixFD.exact_ff2 f hf
  | k + 2, _, hp =>
    match odd_k k hp with
    | ⟨m, hm⟩ => by
      rw [hm] at hp ⊢
      exact LibFixFD.exact_ff m hp f hf

theorem mul_pow' (a b : Nat) : ∀ t, (a * b) ^ t = a ^ t * b ^ t
  | 0 => rfl
  | t + 1 => by
    show (a * b) ^ t * (a * b) = a ^ t * a * (b ^ t * b)
    rw [mul_pow' a b t]; generalize a ^ t = x; generalize b ^ t = y; lib_nat

/-- 4 Fw ≤ 3 N^2 when N = p^(e+1) > 4B. -/
theorem fw_bound (p e B : Nat) (hp : 2 ≤ p) (hN : 4 * B ≤ p ^ (e + 1)) :
    4 * (B * p ^ (e + 1) + p ^ (e + 1) * p ^ e) ≤ 3 * (p ^ (e + 1) * p ^ (e + 1)) := by
  have h2 : p ^ e * 2 ≤ p ^ (e + 1) := Nat.mul_le_mul_left _ hp
  generalize p ^ (e + 1) = N at hN h2 ⊢
  generalize p ^ e = M at h2 ⊢
  have a1 : 4 * B * N ≤ N * N := Nat.mul_le_mul_right N hN
  have a2 : 4 * (N * M) ≤ 2 * (N * N) :=
    Nat.le_trans (Nat.le_of_eq (by lib_nat : 4 * (N * M) = 2 * N * (M * 2)))
      (Nat.le_trans (Nat.mul_le_mul_left (2 * N) h2) (Nat.le_of_eq (by lib_nat)))
  refine Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_trans (Nat.add_le_add a1 a2) (Nat.le_of_eq (by lib_nat)))

/-- X · 27^m < 64^m when X < 2^m. -/
theorem x27 (X m : Nat) (h : X < 2 ^ m) : X * 27 ^ m < 64 ^ m := by
  have h1 : X * 27 ^ m < 2 ^ m * 27 ^ m := Nat.mul_lt_mul_of_pos_right h (pow_pos' (by decide) m)
  have h2 : 2 ^ m * 27 ^ m ≤ 64 ^ m := by
    rw [← mul_pow']; exact pow_le (by decide) m
  exact Nat.lt_of_lt_of_le h1 h2

/-- **The number of rounds.** -/
theorem lt_of_mul_lt {a b c : Nat} (h : a * c < b * c) : a < b :=
  match Nat.lt_or_ge a b with
  | .inl h' => h'
  | .inr h' => absurd (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_right c h')) (Nat.lt_irrefl _)

/-- **The number of rounds.** -/
theorem t_choice (X Fw NN : Nat) (h4 : 4 * Fw ≤ 3 * NN) (hNN : 1 ≤ NN) :
    X * Fw ^ (3 * depth X) < NN ^ (3 * depth X) := by
  have hX := depth_spec X
  generalize depth X = m at hX ⊢
  have e3 : 3 ^ (3 * m) = 27 ^ m := (pow_mul' 3 3 m).symm
  have e4 : 4 ^ (3 * m) = 64 ^ m := (pow_mul' 4 3 m).symm
  have a2 : X * 3 ^ (3 * m) < 4 ^ (3 * m) := by rw [e3, e4]; exact x27 X m hX
  generalize 3 * m = t at a2 ⊢
  have a1 : X * Fw ^ t * 4 ^ t ≤ X * 3 ^ t * NN ^ t := by
    have b1 : (Fw * 4) ^ t ≤ (3 * NN) ^ t := pow_le (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm Fw 4)) h4) t
    rw [mul_pow', mul_pow'] at b1
    exact Nat.le_trans (Nat.le_of_eq (by generalize Fw ^ t = u; generalize (4 : Nat) ^ t = v; lib_nat))
      (Nat.le_trans (Nat.mul_le_mul_left X b1) (Nat.le_of_eq (by generalize (3 : Nat) ^ t = u; generalize NN ^ t = v; lib_nat)))
  have a3 : X * 3 ^ t * NN ^ t < 4 ^ t * NN ^ t := Nat.mul_lt_mul_of_pos_right a2 (pow_pos' hNN t)
  exact lt_of_mul_lt (Nat.lt_of_le_of_lt a1 (Nat.lt_of_lt_of_le a3 (Nat.le_of_eq (by
    generalize (4 : Nat) ^ t = u; generalize NN ^ t = v; lib_nat))))

/-- **The amplification parameter.** -/
theorem j_choice (p S : Nat) (hp : 2 ≤ p) :
    2 * S ≤ sqNat p (depth (depth (2 * S))) ∧ 2 ^ depth (depth (2 * S)) ≤ 2 * depth (2 * S) + 1 ∧
      3 ^ depth (depth (2 * S)) ≤ (2 * depth (2 * S) + 1) * (2 * depth (2 * S) + 1) := by
  refine ⟨?_, depth_le _, depth_three _⟩
  rw [sqNat_pow]
  have h1 := depth_spec (2 * S)
  have h2 := depth_spec (depth (2 * S))
  exact Nat.le_trans (Nat.le_of_lt h1) (Nat.le_trans (pw_le_r (Nat.le_succ 1) (Nat.le_of_lt h2)) (pow_le hp _))

end LibAccClosedField

#print axioms LibAccClosedField.odd_k
#print axioms LibAccClosedField.ff_any
#print axioms LibAccClosedField.mul_pow'
#print axioms LibAccClosedField.fw_bound
#print axioms LibAccClosedField.x27
#print axioms LibAccClosedField.lt_of_mul_lt
#print axioms LibAccClosedField.t_choice
#print axioms LibAccClosedField.j_choice

