/-
  lib/acc/AccEisQ.lean — T46 shared library, P vs NP cell 5' (round 637, ladder Y10b). Eisenstein integers as pairs
  (a, b) = a + b w with w^2 = -1 - w. For the rotation step (u, v) -> (u - z v, v + z u), z in {1, w, w^2}, the
  quantity Q = N4 u + N4 v (N4 = four times the norm, a natural number) satisfies 4 Q' <= 15 Q (step_le); iterating
  from (1, 0), (0, 0) gives 4^n Q_n <= 4 * 15^n (run_le) and 4^n N4 (u_n + v_n) <= 8 * 15^n (out_le). This is the
  exponential-sum bound behind the character-sum lower bound for the second count bit (ladder Y10, PNP_MAG 636).
    mulw, mulw2, zm, padd, psub, step, nI, n4, dI, rI, n4_cast, id0, id1, id2, idS, idP, sq_le, cast_eq, d_bound,
    natL1, natL2, fin, step_le, run, Qn, run_le, n4_sum, out_le
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.IntRing
import lib.Semi
import lib.ModN
namespace LibAccEisQ
set_option autoImplicit false

def mulw (e : Int × Int) : Int × Int := (-e.2, e.1 - e.2)
def mulw2 (e : Int × Int) : Int × Int := (e.2 - e.1, -e.1)
def zm (c : Nat) (e : Int × Int) : Int × Int :=
  match c with
  | 0 => e
  | 1 => mulw e
  | _ + 2 => mulw2 e
def padd (u v : Int × Int) : Int × Int := (u.1 + v.1, u.2 + v.2)
def psub (u v : Int × Int) : Int × Int := (u.1 - v.1, u.2 - v.2)
def step (c : Nat) (p : (Int × Int) × (Int × Int)) : (Int × Int) × (Int × Int) :=
  (psub p.1 (zm c p.2), padd p.2 (zm c p.1))

/-- Four times the norm, as an integer. -/
def nI (e : Int × Int) : Int := (2 * e.1 - e.2) * (2 * e.1 - e.2) + 3 * (e.2 * e.2)
/-- Four times the norm, as a natural number. -/
def n4 (e : Int × Int) : Nat :=
  (2 * e.1 - e.2).natAbs * (2 * e.1 - e.2).natAbs + 3 * (e.2.natAbs * e.2.natAbs)
def dI (u v : Int × Int) : Int := u.2 * v.1 - u.1 * v.2
def rI (u v : Int × Int) : Int := 2 * (v.1 * u.1 - v.2 * u.1 + v.2 * u.2) - dI u v

theorem n4_cast (e : Int × Int) : (n4 e : Int) = nI e := by
  unfold n4 nI
  rw [Int.natCast_add, Int.natAbs_mul_self, Int.natCast_mul, Int.natAbs_mul_self]
  rfl

theorem id0 (u v : Int × Int) : nI (psub u v) + nI (padd v u) = 2 * (nI u + nI v) := by
  obtain ⟨a, b⟩ := u; obtain ⟨c, d⟩ := v
  unfold nI psub padd; dsimp only; lib_int

theorem id1 (u v : Int × Int) : nI (psub u (mulw v)) + nI (padd v (mulw u)) = 2 * (nI u + nI v) - 12 * dI u v := by
  obtain ⟨a, b⟩ := u; obtain ⟨c, d⟩ := v
  unfold nI psub padd mulw dI; dsimp only; lib_int

theorem id2 (u v : Int × Int) : nI (psub u (mulw2 v)) + nI (padd v (mulw2 u)) = 2 * (nI u + nI v) + 12 * dI u v := by
  obtain ⟨a, b⟩ := u; obtain ⟨c, d⟩ := v
  unfold nI psub padd mulw2 dI; dsimp only; lib_int

theorem idS (u v : Int × Int) : (nI u + nI v) * (nI u + nI v)
    = 48 * (dI u v * dI u v) + ((nI u - nI v) * (nI u - nI v) + 16 * (rI u v * rI u v)) := by
  obtain ⟨a, b⟩ := u; obtain ⟨c, d⟩ := v
  unfold nI rI dI; dsimp only; lib_int

theorem idP (u v : Int × Int) : nI (padd u v) + nI (psub u v) = 2 * (nI u + nI v) := by
  obtain ⟨a, b⟩ := u; obtain ⟨c, d⟩ := v
  unfold nI psub padd; dsimp only; lib_int

theorem sq_le {a b : Nat} (h : a * a ≤ b * b) : a ≤ b :=
  match Nat.decLe a b with
  | isTrue hab => hab
  | isFalse hn => by
    have hgt : b + 1 ≤ a := Nat.gt_of_not_le hn
    have h2 : (b + 1) * (b + 1) ≤ a * a := Nat.mul_le_mul hgt hgt
    have h3 : b * b + 1 ≤ (b + 1) * (b + 1) := by
      have e : (b + 1) * (b + 1) = b * b + 1 + (b + b) := by lib_nat
      rw [e]; exact Nat.le_add_right _ _
    exact absurd (Nat.le_trans h3 (Nat.le_trans h2 h)) (Nat.not_succ_le_self _)

theorem cast_eq {a b : Nat} (h : (a : Int) = (b : Int)) : a = b := Int.ofNat.inj h

/-- 48 |d| <= 7 Q. -/
theorem d_bound (u v : Int × Int) : 48 * (dI u v).natAbs ≤ 7 * (n4 u + n4 v) := by
  have hS := idS u v
  have hN : ((n4 u + n4 v) * (n4 u + n4 v) : Nat)
      = 48 * ((dI u v).natAbs * (dI u v).natAbs) + ((nI u - nI v).natAbs * (nI u - nI v).natAbs
        + 16 * ((rI u v).natAbs * (rI u v).natAbs)) := by
    apply cast_eq
    rw [Int.natCast_mul, Int.natCast_add, n4_cast, n4_cast, Int.natCast_add, Int.natCast_mul,
      Int.natAbs_mul_self, Int.natCast_add, Int.natAbs_mul_self, Int.natCast_mul, Int.natAbs_mul_self]
    exact hS
  apply sq_le
  have h1 : 48 * ((dI u v).natAbs * (dI u v).natAbs) ≤ (n4 u + n4 v) * (n4 u + n4 v) := by
    rw [hN]; exact Nat.le_add_right _ _
  generalize (dI u v).natAbs = m at h1 ⊢
  generalize n4 u + n4 v = Q at h1 ⊢
  have e1 : 48 * m * (48 * m) = 48 * (48 * (m * m)) := by lib_nat
  have e2 : 7 * Q * (7 * Q) = 48 * (Q * Q) + Q * Q := by lib_nat
  rw [e1, e2]
  exact Nat.le_trans (Nat.mul_le_mul_left 48 h1) (Nat.le_add_right _ _)

theorem le_of_eq_add {a b c : Nat} (h : a + c = b) : a ≤ b := by
  rw [← h]; exact Nat.le_add_right a c

theorem natL1 (A Q k : Nat) (h : A + 12 * k = 2 * Q) : 4 * A ≤ 15 * Q := by
  have e : 4 * A + (48 * k + 7 * Q) = 15 * Q :=
    calc 4 * A + (48 * k + 7 * Q) = 4 * (A + 12 * k) + 7 * Q := by lib_nat
      _ = 4 * (2 * Q) + 7 * Q := by rw [h]
      _ = 15 * Q := by lib_nat
  rw [← e]; exact Nat.le_add_right _ _

theorem natL2 (A Q k : Nat) (h : A = 2 * Q + 12 * k) (hk : 48 * k ≤ 7 * Q) : 4 * A ≤ 15 * Q := by
  rw [h]
  have e1 : 4 * (2 * Q + 12 * k) = 8 * Q + 48 * k := by lib_nat
  have e2 : 15 * Q = 8 * Q + 7 * Q := by lib_nat
  rw [e1, e2]; exact Nat.add_le_add_left hk _

/-- From A = 2 Q -+ 12 d and 48 |d| <= 7 Q to 4 A <= 15 Q. -/
theorem fin (A Q : Nat) (d : Int) (hd : 48 * d.natAbs ≤ 7 * Q)
    (h : (A : Int) = 2 * (Q : Int) - 12 * d ∨ (A : Int) = 2 * (Q : Int) + 12 * d) : 4 * A ≤ 15 * Q := by
  cases d with
  | ofNat k =>
    have hk : 48 * k ≤ 7 * Q := hd
    cases h with
    | inl h =>
      apply natL1 A Q k; apply cast_eq
      rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, h]
      show 2 * (Q : Int) - 12 * (k : Int) + 12 * (k : Int) = 2 * (Q : Int); lib_int
    | inr h =>
      apply natL2 A Q k _ hk; apply cast_eq
      rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, h]; rfl
  | negSucc k =>
    have hk : 48 * (k + 1) ≤ 7 * Q := hd
    have e : Int.negSucc k = -(((k + 1 : Nat)) : Int) := rfl
    rw [e] at h
    cases h with
    | inl h =>
      apply natL2 A Q (k + 1) _ hk; apply cast_eq
      rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, h]
      generalize ((k + 1 : Nat) : Int) = K
      show 2 * (Q : Int) - 12 * -K = 2 * (Q : Int) + 12 * K; lib_int
    | inr h =>
      apply natL1 A Q (k + 1); apply cast_eq
      rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, h]
      generalize ((k + 1 : Nat) : Int) = K
      show 2 * (Q : Int) + 12 * -K + 12 * K = 2 * (Q : Int); lib_int

/-- **One rotation step: 4 Q' <= 15 Q.** -/
theorem step_le (c : Nat) (u v : Int × Int) :
    4 * (n4 (step c (u, v)).1 + n4 (step c (u, v)).2) ≤ 15 * (n4 u + n4 v) := by
  have hd := d_bound u v
  match c with
  | 0 =>
    have h : n4 (psub u v) + n4 (padd v u) = 2 * (n4 u + n4 v) := by
      apply cast_eq
      rw [Int.natCast_add, Int.natCast_mul, Int.natCast_add, n4_cast, n4_cast, n4_cast, n4_cast]
      exact id0 u v
    show 4 * (n4 (psub u v) + n4 (padd v u)) ≤ 15 * (n4 u + n4 v)
    rw [h]
    generalize n4 u + n4 v = Q
    have e : 15 * Q = 4 * (2 * Q) + 7 * Q := by lib_nat
    rw [e]; exact Nat.le_add_right _ _
  | 1 =>
    show 4 * (n4 (psub u (mulw v)) + n4 (padd v (mulw u))) ≤ 15 * (n4 u + n4 v)
    apply fin _ _ (dI u v) hd
    apply Or.inl
    rw [Int.natCast_add, Int.natCast_add, n4_cast, n4_cast, n4_cast, n4_cast]
    exact id1 u v
  | k + 2 =>
    show 4 * (n4 (psub u (mulw2 v)) + n4 (padd v (mulw2 u))) ≤ 15 * (n4 u + n4 v)
    apply fin _ _ (dI u v) hd
    apply Or.inr
    rw [Int.natCast_add, Int.natCast_add, n4_cast, n4_cast, n4_cast, n4_cast]
    exact id2 u v

def run (l : Nat → Nat) : Nat → (Int × Int) × (Int × Int)
  | 0 => ((1, 0), (0, 0))
  | n + 1 => step (LibMod.md 3 (l n)) (run l n)

def Qn (p : (Int × Int) × (Int × Int)) : Nat := n4 p.1 + n4 p.2

/-- **Iterated bound: 4^n Q_n <= 4 * 15^n.** -/
theorem run_le (l : Nat → Nat) : ∀ n, 4 ^ n * Qn (run l n) ≤ 4 * 15 ^ n
  | 0 => Nat.le_refl _
  | n + 1 => by
    have ih := run_le l n
    have hs : 4 * Qn (run l (n + 1)) ≤ 15 * Qn (run l n) := by
      show 4 * (n4 (step (LibMod.md 3 (l n)) (run l n)).1 + n4 (step (LibMod.md 3 (l n)) (run l n)).2)
        ≤ 15 * (n4 (run l n).1 + n4 (run l n).2)
      generalize run l n = p
      obtain ⟨u, v⟩ := p
      exact step_le _ u v
    have e1 : 4 ^ (n + 1) * Qn (run l (n + 1)) = 4 ^ n * (4 * Qn (run l (n + 1))) := by
      generalize Qn (run l (n + 1)) = X; show 4 ^ n * 4 * X = 4 ^ n * (4 * X); lib_nat
    have e2 : 4 * 15 ^ (n + 1) = 15 * (4 * 15 ^ n) := by
      show 4 * (15 ^ n * 15) = 15 * (4 * 15 ^ n); lib_nat
    rw [e1, e2]
    refine Nat.le_trans (Nat.mul_le_mul_left _ hs) ?_
    have e3 : 4 ^ n * (15 * Qn (run l n)) = 15 * (4 ^ n * Qn (run l n)) := by
      generalize Qn (run l n) = X; generalize 4 ^ n = Y; lib_nat
    rw [e3]; exact Nat.mul_le_mul_left 15 ih

theorem n4_sum (u v : Int × Int) : n4 (padd u v) ≤ 2 * (n4 u + n4 v) := by
  have h : n4 (padd u v) + n4 (psub u v) = 2 * (n4 u + n4 v) := by
    apply cast_eq
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_add, n4_cast, n4_cast, n4_cast, n4_cast]
    exact idP u v
  rw [← h]; exact Nat.le_add_right _ _

/-- **Output bound: 4^n N4 (u_n + v_n) <= 8 * 15^n.** -/
theorem out_le (l : Nat → Nat) (n : Nat) : 4 ^ n * n4 (padd (run l n).1 (run l n).2) ≤ 8 * 15 ^ n := by
  have h1 := Nat.mul_le_mul_left (4 ^ n) (n4_sum (run l n).1 (run l n).2)
  have h2 := Nat.mul_le_mul_left 2 (run_le l n)
  have e : 4 ^ n * (2 * (n4 (run l n).1 + n4 (run l n).2)) = 2 * (4 ^ n * Qn (run l n)) := by
    show 4 ^ n * (2 * Qn (run l n)) = 2 * (4 ^ n * Qn (run l n))
    generalize Qn (run l n) = X; generalize 4 ^ n = Y; lib_nat
  have e2 : 2 * (4 * 15 ^ n) = 8 * 15 ^ n := by generalize 15 ^ n = Y; lib_nat
  rw [e] at h1; rw [e2] at h2
  exact Nat.le_trans h1 h2


end LibAccEisQ

#print axioms LibAccEisQ.mulw
#print axioms LibAccEisQ.mulw2
#print axioms LibAccEisQ.zm
#print axioms LibAccEisQ.padd
#print axioms LibAccEisQ.psub
#print axioms LibAccEisQ.step
#print axioms LibAccEisQ.nI
#print axioms LibAccEisQ.n4
#print axioms LibAccEisQ.dI
#print axioms LibAccEisQ.rI
#print axioms LibAccEisQ.n4_cast
#print axioms LibAccEisQ.id0
#print axioms LibAccEisQ.id1
#print axioms LibAccEisQ.id2
#print axioms LibAccEisQ.idS
#print axioms LibAccEisQ.idP
#print axioms LibAccEisQ.sq_le
#print axioms LibAccEisQ.cast_eq
#print axioms LibAccEisQ.d_bound
#print axioms LibAccEisQ.natL1
#print axioms LibAccEisQ.natL2
#print axioms LibAccEisQ.fin
#print axioms LibAccEisQ.step_le
#print axioms LibAccEisQ.run
#print axioms LibAccEisQ.Qn
#print axioms LibAccEisQ.run_le
#print axioms LibAccEisQ.n4_sum
#print axioms LibAccEisQ.out_le

#print axioms LibAccEisQ.le_of_eq_add
