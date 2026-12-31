/-
  lib/TwoSqP3.lean — T46 shared library (G1515b, Jacobi's two-square formula): the prime p ≡ 3 (mod 4) part.

    inner, Qb      Qb n A = Σ_{1 ≤ a < A} #{b < A : a² + b² = n}
    cntB_S1, Q_Qb  Q n = Qb n (n + 1)
    Qb_ext         Qb n A = Qb n (n + 1 + B)   (larger ranges add nothing)
    Q_p3_scale     p = 4k+3 prime: Q(p²·m) = Q(m)
    Q_p3_zero      p = 4k+3 prime, p ∤ n: Q(p·n) = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SumScale
import lib.SumSqPrime

namespace LibTwoSqP3
open LibMod LibSumScale LibTwoSqCount

def inner (n a : Nat) (A : Nat) : Nat := S1 (fun b => cond (Nat.beq (a * a + b * b) n) 1 0) A

def Qb (n A : Nat) : Nat := S1 (fun a => cond (Nat.beq a 0) 0 (inner n a A)) A

theorem cntB_S1 (n a : Nat) : ∀ B, cntB n a B = inner n a B
  | 0 => rfl
  | b + 1 => by
    show cntB n a b + _ = inner n a b + _
    rw [cntB_S1 n a b]

theorem cntA_S1 (n : Nat) : ∀ A, cntA n A = S1 (fun a => cond (Nat.beq a 0) 0 (inner n a (n + 1))) (A + 1)
  | 0 => rfl
  | A + 1 => by
    show cntA n A + cntB n (A + 1) (n + 1) = S1 _ (A + 1) + cond (Nat.beq (A + 1) 0) 0 (inner n (A + 1) (n + 1))
    rw [cntA_S1 n A, cntB_S1]
    rfl

theorem Q_Qb (n : Nat) : Q n = Qb n (n + 1) := cntA_S1 n n

theorem sq_big {a b n : Nat} (h : n + 1 ≤ a) : a * a + b * b ≠ n := fun e => by
  have h1 : a ≤ a * a := by
    cases a with
    | zero => exact Nat.le_refl 0
    | succ a' => exact Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ a')
  have h2 : a * a ≤ a * a + b * b := Nat.le_add_right _ _
  rw [e] at h2
  exact Nat.lt_irrefl n (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) h) (Nat.le_trans h1 h2))

theorem beq_false_of_ne {x y : Nat} (h : x ≠ y) : Nat.beq x y = false := by
  cases e : Nat.beq x y
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h

theorem inner_ext (n a B : Nat) : inner n a (n + 1 + B) = inner n a (n + 1) :=
  S1_zero_tail _ (n + 1) B (fun j _ => by
    show cond (Nat.beq (a * a + (n + 1 + j) * (n + 1 + j)) n) 1 0 = 0
    rw [beq_false_of_ne (fun e => sq_big (a := n + 1 + j) (b := a) (n := n) (Nat.le_add_right _ _)
      (by rw [Nat.add_comm]; exact e))]
    rfl)

theorem inner_big {n a : Nat} (h : n + 1 ≤ a) : ∀ B, inner n a B = 0
  | 0 => rfl
  | B + 1 => by
    show inner n a B + cond (Nat.beq (a * a + B * B) n) 1 0 = 0
    rw [inner_big h B, beq_false_of_ne (sq_big h)]
    rfl

theorem Qb_ext (n B : Nat) : Qb n (n + 1 + B) = Qb n (n + 1) := by
  unfold Qb
  rw [S1_zero_tail _ (n + 1) B (fun j _ => by
    show cond (Nat.beq (n + 1 + j) 0) 0 (inner n (n + 1 + j) (n + 1 + B)) = 0
    rw [inner_big (Nat.le_add_right _ _)]
    cases Nat.beq (n + 1 + j) 0 <;> rfl)]
  exact S1_ext _ _ _ (fun a _ => by
    show cond (Nat.beq a 0) 0 (inner n a (n + 1 + B)) = cond (Nat.beq a 0) 0 (inner n a (n + 1))
    rw [inner_ext])

theorem inner_zero_of {n a : Nat} (h : ∀ b, a * a + b * b ≠ n) : ∀ B, inner n a B = 0
  | 0 => rfl
  | B + 1 => by
    show inner n a B + cond (Nat.beq (a * a + B * B) n) 1 0 = 0
    rw [inner_zero_of h B, beq_false_of_ne (h B)]
    rfl

theorem both_dvd (k : Nat) (hp : LibZp.Prime1 (4 * k + 2)) {a b : Nat} (h : 4 * k + 2 + 1 ∣ a * a + b * b) :
    4 * k + 2 + 1 ∣ a ∧ 4 * k + 2 + 1 ∣ b :=
  ⟨LibSumSqPrime.p3_dvd k hp h, LibSumSqPrime.p3_dvd k hp (by rw [show b * b + a * a = a * a + b * b by lib_nat]; exact h)⟩

theorem beq_cancel {P X Y : Nat} (hP : 0 < P) : Nat.beq (P * P * X) (P * P * Y) = Nat.beq X Y := by
  cases e : Nat.beq X Y
  · exact beq_false_of_ne (fun h => by
      have := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hP hP) h
      rw [this] at e
      exact absurd e (by rw [LibMod.beq_self]; exact fun h => Bool.noConfusion h))
  · rw [Nat.eq_of_beq_eq_true e]; exact LibMod.beq_self _

theorem Q_p3_scale (k : Nat) (hp : LibZp.Prime1 (4 * k + 2)) (m : Nat) :
    Q ((4 * k + 2 + 1) * (4 * k + 2 + 1) * m) = Q m := by
  have hP : 0 < 4 * k + 2 + 1 := Nat.zero_lt_succ _
  generalize hPdef : 4 * k + 2 + 1 = P at hP
  have hpP : LibZp.Prime1 (4 * k + 2) := hp
  have dv : ∀ {a b : Nat}, P ∣ a * a + b * b → P ∣ a ∧ P ∣ b := fun h => by
    rw [← hPdef] at h ⊢; exact both_dvd k hpP h
  -- ranges
  obtain ⟨B1, hB1⟩ := LibHeckeRel.ex_add (show P * P * m + 1 ≤ P * (P * m + 1) by
    rw [show P * (P * m + 1) = P * P * m + P by lib_nat]; exact Nat.add_le_add_left hP _)
  obtain ⟨q, hq⟩ := LibHeckeRel.ex_add hP
  obtain ⟨B2, hB2⟩ := LibHeckeRel.ex_add (show m + 1 ≤ P * m + 1 from
    Nat.succ_le_succ (by rw [hq, show (q + 1) * m = q * m + m by lib_nat]; exact Nat.le_add_left m (q * m)))
  rw [Q_Qb, Q_Qb, ← Qb_ext (P * P * m) B1, ← Qb_ext m B2,
    show P * P * m + 1 + B1 = P * (P * m + 1) by rw [hB1]; lib_nat,
    show m + 1 + B2 = P * m + 1 by rw [hB2]; lib_nat]
  unfold Qb
  rw [S1_scale hP _ (fun a ha => by
    show cond (Nat.beq a 0) 0 (inner (P * P * m) a (P * (P * m + 1))) = 0
    rw [inner_zero_of (fun b e => ha (dv (by rw [e]; exact ⟨P * m, by lib_nat⟩)).1)]
    cases Nat.beq a 0 <;> rfl) (P * m + 1)]
  refine S1_ext _ _ _ (fun a' _ => ?_)
  show cond (Nat.beq (P * a') 0) 0 (inner (P * P * m) (P * a') (P * (P * m + 1)))
    = cond (Nat.beq a' 0) 0 (inner m a' (P * m + 1))
  have hz : Nat.beq (P * a') 0 = Nat.beq a' 0 := by
    cases a' with
    | zero => rfl
    | succ a'' =>
      rw [beq_false_of_ne (Nat.ne_of_gt (Nat.mul_pos hP (Nat.zero_lt_succ a''))),
        beq_false_of_ne (Nat.ne_of_gt (Nat.zero_lt_succ a''))]
  rw [hz]
  have hin : inner (P * P * m) (P * a') (P * (P * m + 1)) = inner m a' (P * m + 1) := by
    unfold inner
    rw [S1_scale hP _ (fun b hb => by
      show cond (Nat.beq (P * a' * (P * a') + b * b) (P * P * m)) 1 0 = 0
      rw [beq_false_of_ne (fun e => hb (dv (by rw [e]; exact ⟨P * m, by lib_nat⟩)).2)]
      rfl) (P * m + 1)]
    exact S1_ext _ _ _ (fun b' _ => by
      show cond (Nat.beq (P * a' * (P * a') + P * b' * (P * b')) (P * P * m)) 1 0
        = cond (Nat.beq (a' * a' + b' * b') m) 1 0
      rw [show P * a' * (P * a') + P * b' * (P * b') = P * P * (a' * a' + b' * b') by lib_nat, beq_cancel hP])
  rw [hin]

theorem Q_p3_zero (k : Nat) (hp : LibZp.Prime1 (4 * k + 2)) {n : Nat} (hn : ¬ 4 * k + 2 + 1 ∣ n) :
    Q ((4 * k + 2 + 1) * n) = 0 := by
  have hP : 0 < 4 * k + 2 + 1 := Nat.zero_lt_succ _
  rw [Q_Qb]
  unfold Qb
  have : ∀ A a, cond (Nat.beq a 0) 0 (inner ((4 * k + 2 + 1) * n) a A) = 0 := fun A a => by
    rw [inner_zero_of (fun b e => by
      obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := both_dvd k hp (show 4 * k + 2 + 1 ∣ a * a + b * b by rw [e]; exact ⟨n, rfl⟩)
      apply hn
      refine ⟨a' * a' + b' * b', Nat.eq_of_mul_eq_mul_left hP ?_⟩
      rw [← e, ha', hb']; lib_nat)]
    cases Nat.beq a 0 <;> rfl
  generalize (4 * k + 2 + 1) * n + 1 = A
  exact (S1_ext _ (fun _ => 0) A (fun a _ => this A a)).trans (by
    induction A with
    | zero => rfl
    | succ A ih => show S1 (fun _ => 0) A + 0 = 0; rw [ih])

end LibTwoSqP3

#print axioms LibTwoSqP3.cntB_S1
#print axioms LibTwoSqP3.cntA_S1
#print axioms LibTwoSqP3.Q_Qb
#print axioms LibTwoSqP3.sq_big
#print axioms LibTwoSqP3.inner_ext
#print axioms LibTwoSqP3.inner_big
#print axioms LibTwoSqP3.Qb_ext
#print axioms LibTwoSqP3.inner_zero_of
#print axioms LibTwoSqP3.both_dvd
#print axioms LibTwoSqP3.beq_cancel
#print axioms LibTwoSqP3.Q_p3_scale
#print axioms LibTwoSqP3.Q_p3_zero

#print axioms LibTwoSqP3.beq_false_of_ne
