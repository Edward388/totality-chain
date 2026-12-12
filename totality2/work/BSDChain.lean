/-
  BSDChain.lean
  Point counts, the trivial and the Hasse bound, for the curves of the BSD table (T39).

  Lean 4 core plus FTAChain, FrobChain, QRChain and ESChain. Proofs are hand-written terms
  and rewriting; no omega / simp / ring / decide / norm_num / linarith. Concrete numerical
  checks use `rfl`.

  Proved here:
    legV_le_two, sum_le_two      (d|p) + 1 ≤ 2, so Σ_{x<p} ≤ 2p
    nE_upper, nE_lower           11a, every odd prime p: 1 ≤ #E(F_p) ≤ 2p + 1
    trivial_bound                11a, every odd prime p: #E(F_p) ≤ p + 1 + p and
                                 p + 1 ≤ #E(F_p) + p, i.e. |a_p| ≤ p
    hasse_check                  11a, 37a, 389a, 5077a: a_p² ≤ 4p for every prime p < 100 (rfl)
    ap_table                     a_p for p < 30 on 37a, 389a, 5077a (the values of NUMERIC_BSD.txt)
    r3_add, r3_mul, r3_spec      residues mod 3 as a ring homomorphism ℕ → Z3
    desc2, desc3, desc6          2-isogeny descent for E' : y² = x³ + 36x: N² = d M⁴ + (36/d) e⁴
                                 with d = 2, 3, 6 forces 3 ∣ M and 3 ∣ e (no primitive solution)
    real_insoluble               d < 0: no real solution with (M, e) ≠ 0
    points_E                     the 2-torsion of E : y² = x³ − 9x gives α(E) = {±1, ±3}
                                 With the descent exact sequence (cited): rank E(Q) = 0.
-/
import ESChain

namespace BSDChain
open FTAChain FrobChain QRChain ESChain

/-! ## The trivial bound for 11a, every odd prime -/

theorem legV_le_two (p d : Nat) : legV p d ≤ 2 :=
  match legV_cases p d with
  | Or.inl e => by rw [e]; exact Nat.zero_le 2
  | Or.inr (Or.inl e) => by rw [e]; exact Nat.le_succ 1
  | Or.inr (Or.inr e) => by rw [e]; exact Nat.le_refl 2

theorem sum_le_two : ∀ (n : Nat) (f : Nat → Nat), (∀ k, f k ≤ 2) → sumTo n f ≤ 2 * n
  | 0, _, _ => Nat.le_refl 0
  | n + 1, f, h => Nat.add_le_add (sum_le_two n f h) (h n)

theorem nE_upper (h : Nat) (hp : Pr (h + h + 1)) : nE (h + h + 1) ≤ 2 * (h + h + 1) + 1 := by
  rw [nE_formula h hp, Nat.add_comm 1]
  exact Nat.add_le_add_right (sum_le_two _ _ (fun x => legV_le_two _ (dx x))) 1

theorem nE_lower (p : Nat) : 1 ≤ nE p := Nat.le_add_left 1 (affE p)

/-- |a_p| ≤ p for 11a and every odd prime p: −p ≤ p + 1 − #E(F_p) ≤ p. -/
theorem trivial_bound (h : Nat) (hp : Pr (h + h + 1)) :
    nE (h + h + 1) ≤ (h + h + 1) + 1 + (h + h + 1) ∧ (h + h + 1) + 1 ≤ nE (h + h + 1) + (h + h + 1) := by
  refine ⟨?_, ?_⟩
  · have e : (h + h + 1) + 1 + (h + h + 1) = 2 * (h + h + 1) + 1 := by
      rw [Nat.add_right_comm, Nat.two_mul]
    rw [e]
    exact nE_upper h hp
  · rw [Nat.add_comm (nE (h + h + 1))]
    exact Nat.add_le_add_left (nE_lower _) _

/-! ## Counting on a general model, with the core `%` -/

/-- Affine solutions of L(x,y) ≡ R(x,y) (mod p); the equation of a curve with every
    coefficient moved to the side where it is nonnegative. -/
def cntG (L R : Nat → Nat → Nat) (p : Nat) : Nat :=
  sumTo p (fun x => sumTo p (fun y => b2n (Nat.beq (L x y % p) (R x y % p))))

/-- 11a: y² + y = x³ − x²  ⇔  y² + y + x² ≡ x³. -/
def L11 (x y : Nat) : Nat := y * y + y + x * x
def R11 (x _ : Nat) : Nat := x * x * x
/-- 37a: y² + y = x³ − x. -/
def L37 (x y : Nat) : Nat := y * y + y + x
def R37 (x _ : Nat) : Nat := x * x * x
/-- 389a: y² + y = x³ + x² − 2x. -/
def L389 (x y : Nat) : Nat := y * y + y + 2 * x
def R389 (x _ : Nat) : Nat := x * x * x + x * x
/-- 5077a: y² + y = x³ − 7x + 6. -/
def L5077 (x y : Nat) : Nat := y * y + y + 7 * x
def R5077 (x _ : Nat) : Nat := x * x * x + 6

/-- a_p² ≤ 4p for n = #E(F_p), in ℕ: (p+1−n)² + (n−(p+1))² ≤ 4p (one of the two is 0). -/
def hasseOK (p n : Nat) : Bool :=
  Nat.ble ((p + 1 - n) * (p + 1 - n) + (n - (p + 1)) * (n - (p + 1))) (4 * p)

def hasseAll (p : Nat) : Bool :=
  hasseOK p (cntG L11 R11 p + 1) && hasseOK p (cntG L37 R37 p + 1) &&
  hasseOK p (cntG L389 R389 p + 1) && hasseOK p (cntG L5077 R5077 p + 1)

def primes100 : List Nat :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- **Hasse bound, checked.** For 11a, 37a, 389a and 5077a and every prime p < 100
    (good or bad), a_p² ≤ 4p. -/
theorem hasse_check : primes100.all hasseAll = true := by rfl

def apG (L R : Nat → Nat → Nat) (p : Nat) : Int := Int.ofNat (p + 1) - Int.ofNat (cntG L R p + 1)

def primes30 : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]

set_option maxRecDepth 100000 in
/-- a_p for p < 30, the values printed in NUMERIC_BSD.txt (computed there by Legendre sums). -/
theorem ap_table :
    primes30.map (apG L37 R37) = [-2, -3, -2, -1, -5, -2, 0, 0, 2, 6] ∧
    primes30.map (apG L389 R389) = [-2, -2, -3, -5, -4, -3, -6, 5, -4, -6] ∧
    primes30.map (apG L5077 R5077) = [-2, -3, -4, -4, -6, -4, -4, -7, -6, -6] := by
  refine ⟨rfl, rfl, rfl⟩

/-! ## 2-isogeny descent for y² = x³ − 9x (3 is not a congruent number)

  E : y² = x³ − 9x = x(x² − 9) and E' : y² = x³ + 36x = x(x² + 36) are 2-isogenous.
  The descent maps α : E(Q) → Q*/Q*², α' : E'(Q) → Q*/Q*² send (x, y) ↦ x (x ≠ 0) and
  (0,0) ↦ b. Their images lie in the classes of the divisors of b = −9, resp. b' = 36:
  {±1, ±3} and {±1, ±2, ±3, ±6}. A class d is in the image iff N² = d M⁴ + (b/d) e⁴ has a
  solution with gcd(M, e) = 1, and rank E(Q) = log₂(#α(E) · #α'(E') / 4)
  (Silverman, AEC X.4; cited). Here:
  * α(E) = {1, −1, 3, −3}: the points O, (0,0), (3,0), (−3,0) (`points_E`);
  * α'(E') ∋ 1 = α'(O) = α'(0,0) (36 is a square);
  * d = −1, −2, −3, −6 are impossible over R (`real_insoluble`);
  * d = 2, 3, 6 force 3 ∣ M and 3 ∣ e (`desc2`, `desc3`, `desc6`), so no primitive solution.
  Hence #α'(E') = 1 and rank E(Q) = log₂(4 · 1 / 4) = 0.
  Residues mod 3 are computed by the homomorphism `r3 : ℕ → Z3`.
-/

inductive Z3 where
  | z0
  | z1
  | z2

open Z3

def Z3.add : Z3 → Z3 → Z3
  | z0, b => b
  | z1, z0 => z1
  | z1, z1 => z2
  | z1, z2 => z0
  | z2, z0 => z2
  | z2, z1 => z0
  | z2, z2 => z1

def Z3.mul : Z3 → Z3 → Z3
  | z0, _ => z0
  | z1, b => b
  | z2, z0 => z0
  | z2, z1 => z2
  | z2, z2 => z1

theorem Z3.add_assoc (a b c : Z3) : (a.add b).add c = a.add (b.add c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem Z3.distrib (a b : Z3) : a.mul (b.add z1) = (a.mul b).add a := by
  cases a <;> cases b <;> rfl

def r3 : Nat → Z3
  | 0 => z0
  | n + 1 => (r3 n).add z1

theorem r3_add (a : Nat) : ∀ b, r3 (a + b) = (r3 a).add (r3 b)
  | 0 => by cases r3 a <;> rfl
  | b + 1 => by
    show (r3 (a + b)).add z1 = (r3 a).add ((r3 b).add z1)
    rw [r3_add a b, Z3.add_assoc]

theorem r3_mul (a : Nat) : ∀ b, r3 (a * b) = (r3 a).mul (r3 b)
  | 0 => by cases r3 a <;> rfl
  | b + 1 => by
    show r3 (a * b + a) = (r3 a).mul ((r3 b).add z1)
    rw [r3_add, r3_mul a b, Z3.distrib]

/-- Every n is 3a, 3a + 1 or 3a + 2, and r3 tells which. -/
theorem r3_spec : ∀ n, ∃ a, (n = 3 * a ∧ r3 n = z0) ∨ (n = 3 * a + 1 ∧ r3 n = z1) ∨
    (n = 3 * a + 2 ∧ r3 n = z2)
  | 0 => ⟨0, Or.inl ⟨rfl, rfl⟩⟩
  | n + 1 => by
    cases r3_spec n with
    | intro a h =>
      cases h with
      | inl h => exact ⟨a, Or.inr (Or.inl ⟨by rw [h.1], by show (r3 n).add z1 = z1; rw [h.2]; rfl⟩)⟩
      | inr h =>
        cases h with
        | inl h => exact ⟨a, Or.inr (Or.inr ⟨by rw [h.1], by show (r3 n).add z1 = z2; rw [h.2]; rfl⟩)⟩
        | inr h => exact ⟨a + 1, Or.inl ⟨by rw [h.1]; rfl, by show (r3 n).add z1 = z0; rw [h.2]; rfl⟩⟩

theorem three_dvd (n : Nat) (h : r3 n = z0) : ∃ a, n = 3 * a := by
  cases r3_spec n with
  | intro a h' =>
    cases h' with
    | inl h' => exact ⟨a, h'.1⟩
    | inr h' =>
      cases h' with
      | inl h' => exact absurd (h.symm.trans h'.2) (fun e => Z3.noConfusion e)
      | inr h' => exact absurd (h.symm.trans h'.2) (fun e => Z3.noConfusion e)

def q4 (x : Nat) : Nat := x * x * (x * x)

theorem r3_sq (x : Nat) : r3 (x * x) = (r3 x).mul (r3 x) := r3_mul x x

theorem r3_q4 (x : Nat) : r3 (q4 x) = ((r3 x).mul (r3 x)).mul ((r3 x).mul (r3 x)) := by
  unfold q4
  rw [r3_mul, r3_sq]

theorem mul_mul_mul (a x b y : Nat) : a * x * (b * y) = a * b * (x * y) := by
  rw [nmul_assoc, ← nmul_assoc x b y, nmul_comm x b, nmul_assoc b x y, ← nmul_assoc a b]

/-- (3a)(3a) = 9·(a·a). -/
theorem sq_three (a : Nat) : 3 * a * (3 * a) = 9 * (a * a) := mul_mul_mul 3 a 3 a

theorem q4_three (b : Nat) : q4 (3 * b) = 81 * q4 b := by
  unfold q4
  rw [sq_three]
  exact mul_mul_mul 9 (b * b) 9 (b * b)

theorem cancel3 (x y : Nat) (h : 3 * x = 3 * y) : x = y := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 2) h
theorem cancel9 (x y : Nat) (h : 9 * x = 9 * y) : x = y := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 8) h

def p4 (x : Z3) : Z3 := (x.mul x).mul (x.mul x)

theorem H1 (n : Z3) : n.mul n = z0 → n = z0 := by
  cases n <;> intro h
  · rfl
  · exact Z3.noConfusion h
  · exact Z3.noConfusion h

theorem H2 (m e : Z3) : z0 = z2.mul ((p4 m).add (p4 e)) → m = z0 ∧ e = z0 := by
  cases m <;> cases e <;> intro h <;> first | exact ⟨rfl, rfl⟩ | exact Z3.noConfusion h

theorem H3 (m e : Z3) : z0 = (p4 m).add (z1.mul (p4 e)) → m = z0 ∧ e = z0 := by
  cases m <;> cases e <;> intro h <;> first | exact ⟨rfl, rfl⟩ | exact Z3.noConfusion h

theorem H4 (n m e : Z3) : n.mul n = (z2.mul (p4 m)).add (z0.mul (p4 e)) → n = z0 ∧ m = z0 := by
  cases n <;> cases m <;> cases e <;> intro h <;> first | exact ⟨rfl, rfl⟩ | exact Z3.noConfusion h

theorem H5 (a b e : Z3) : a.mul a = (z0.mul (p4 b)).add (z2.mul (p4 e)) → e = z0 := by
  cases a <;> cases b <;> cases e <;> intro h <;> first | rfl | exact Z3.noConfusion h

/-- d = 6: N² = 6M⁴ + 6e⁴ ⇒ 3 ∣ M and 3 ∣ e. -/
theorem desc6 (N M e : Nat) (h : N * N = 6 * q4 M + 6 * q4 e) : r3 M = z0 ∧ r3 e = z0 := by
  have k := congrArg r3 h
  rw [r3_sq, r3_add, r3_mul 6, r3_mul 6] at k
  cases three_dvd N (H1 (r3 N) k) with
  | intro a ha =>
    rw [ha, sq_three] at h
    have h' : 3 * (3 * (a * a)) = 3 * (2 * (q4 M + q4 e)) := by
      rw [← nmul_assoc 3 3, h, Nat.left_distrib 2, Nat.left_distrib 3, ← nmul_assoc 3 2,
        ← nmul_assoc 3 2]
    have k2 := congrArg r3 (cancel3 _ _ h')
    rw [r3_mul 3, r3_mul 2, r3_add, r3_q4, r3_q4] at k2
    exact H2 (r3 M) (r3 e) k2

/-- d = 3: N² = 3M⁴ + 12e⁴ ⇒ 3 ∣ M and 3 ∣ e. -/
theorem desc3 (N M e : Nat) (h : N * N = 3 * q4 M + 12 * q4 e) : r3 M = z0 ∧ r3 e = z0 := by
  have k := congrArg r3 h
  rw [r3_sq, r3_add, r3_mul 3, r3_mul 12] at k
  cases three_dvd N (H1 (r3 N) k) with
  | intro a ha =>
    rw [ha, sq_three] at h
    have h' : 3 * (3 * (a * a)) = 3 * (q4 M + 4 * q4 e) := by
      rw [← nmul_assoc 3 3, h, Nat.left_distrib 3, ← nmul_assoc 3 4]
    have k2 := congrArg r3 (cancel3 _ _ h')
    rw [r3_mul 3, r3_add, r3_mul 4, r3_q4, r3_q4] at k2
    exact H3 (r3 M) (r3 e) k2

/-- d = 2: N² = 2M⁴ + 18e⁴ ⇒ 3 ∣ M and 3 ∣ e. -/
theorem desc2 (N M e : Nat) (h : N * N = 2 * q4 M + 18 * q4 e) : r3 M = z0 ∧ r3 e = z0 := by
  have k := congrArg r3 h
  rw [r3_sq, r3_add, r3_mul 2, r3_mul 18, r3_q4, r3_q4] at k
  have hNM := H4 (r3 N) (r3 M) (r3 e) k
  cases three_dvd N hNM.1 with
  | intro a ha =>
    cases three_dvd M hNM.2 with
    | intro b hb =>
      rw [ha, hb, sq_three, q4_three] at h
      have e1 : 2 * (81 * q4 b) = 9 * (18 * q4 b) := by
        rw [← nmul_assoc, ← nmul_assoc]
      have e2 : 18 * q4 e = 9 * (2 * q4 e) := by
        rw [← nmul_assoc]
      have h' : 9 * (a * a) = 9 * (18 * q4 b + 2 * q4 e) := by
        rw [h, e1, e2, Nat.left_distrib]
      have k2 := congrArg r3 (cancel9 _ _ h')
      rw [r3_sq, r3_add, r3_mul 18, r3_mul 2, r3_q4, r3_q4] at k2
      exact ⟨hNM.2, H5 (r3 a) (r3 b) (r3 e) k2⟩

/-- d < 0 and b'/d < 0: N² + |d| M⁴ + |b'/d| e⁴ = 0 forces M = e = 0 (no real point). -/
theorem real_insoluble (N M e c d : Nat) (h : N * N + (c + 1) * q4 M + (d + 1) * q4 e = 0) :
    q4 M = 0 ∧ q4 e = 0 := by
  cases hm : q4 M with
  | zero =>
    cases he : q4 e with
    | zero => exact ⟨rfl, rfl⟩
    | succ k =>
      rw [he] at h
      exact Nat.noConfusion h
  | succ k =>
    rw [hm, Nat.add_right_comm] at h
    exact Nat.noConfusion h

/-- The 2-torsion of E : y² = x³ − 9x gives the classes −1, 3, −3 of α(E). -/
theorem points_E : (0 : Int) * 0 = 0 * 0 * 0 - 9 * 0 ∧ (0 : Int) * 0 = 3 * 3 * 3 - 9 * 3 ∧
    (0 : Int) * 0 = (-3) * (-3) * (-3) - 9 * (-3) := ⟨rfl, rfl, rfl⟩

end BSDChain

#print axioms BSDChain.legV_le_two
#print axioms BSDChain.sum_le_two
#print axioms BSDChain.nE_upper
#print axioms BSDChain.nE_lower
#print axioms BSDChain.trivial_bound
#print axioms BSDChain.hasse_check
#print axioms BSDChain.ap_table
#print axioms BSDChain.Z3.add_assoc
#print axioms BSDChain.Z3.distrib
#print axioms BSDChain.r3_add
#print axioms BSDChain.r3_mul
#print axioms BSDChain.r3_spec
#print axioms BSDChain.three_dvd
#print axioms BSDChain.r3_sq
#print axioms BSDChain.r3_q4
#print axioms BSDChain.mul_mul_mul
#print axioms BSDChain.sq_three
#print axioms BSDChain.q4_three
#print axioms BSDChain.cancel3
#print axioms BSDChain.cancel9
#print axioms BSDChain.H1
#print axioms BSDChain.H2
#print axioms BSDChain.H3
#print axioms BSDChain.H4
#print axioms BSDChain.H5
#print axioms BSDChain.desc6
#print axioms BSDChain.desc3
#print axioms BSDChain.desc2
#print axioms BSDChain.real_insoluble
#print axioms BSDChain.points_E
