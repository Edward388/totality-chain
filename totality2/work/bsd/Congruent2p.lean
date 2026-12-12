/-
  bsd/Congruent2p.lean — T39 cycle 24: the second congruent family n = 2p, p ≡ 5 (mod 8):
  the classes d = 2 and d = 2p of the descent on E' : y² = x³ + 16p²x.

  Lean 4 core plus bsd/CongruentFamily (sum1 lemmas, nonres machinery), bsd/Mod16.

    mu_two5      μ(h, 2) = 2j + 1 for h = 4j + 2 (Gauss's count)
    two_nonres5  2 is not a square mod p = 8j + 5
    desc2_5      d = 2 :  N² = 2M⁴ + 8p²e⁴  ⇒ p ∣ M and p ∣ e
    tbl_2p       mod 16: 2z⁴ + 8w⁴ ≠ u v² (u ≡ 5, 13) unless z, w are both even
    desc2p_5     d = 2p:  N² = 2p M⁴ + 8p e⁴ ⇒ M and e are both even (no primitive solution)
  (d = p: next cycle, with Mod16.case_odd / case_reduced after the divisions; E-side classes after.)
-/
import bsd.CongruentFamily
import bsd.Mod16

namespace Congruent2p
open FTAChain FrobChain QRChain ESChain BSDChain CongruentDescent CongruentFamily

theorem mu_two5 (j : Nat) : mu ((j + j + 1) + (j + j + 1)) 2 = j + j + 1 := by
  unfold mu
  rw [sum1_split]
  have low : sum1 (j + j + 1) (lk ((j + j + 1) + (j + j + 1)) 2) = 0 := by
    apply sum1_zero
    intro k hk hkn
    unfold lk rk
    apply ite_eq_left
    rw [rem_of_lt]
    · show 2 * k ≤ (j + j + 1) + (j + j + 1)
      rw [Nat.two_mul]
      exact Nat.add_le_add hkn hkn
    · show 2 * k < (j + j + 1) + (j + j + 1) + ((j + j + 1) + (j + j + 1)) + 1
      rw [Nat.two_mul]
      exact Nat.lt_succ_of_le (Nat.le_trans (Nat.add_le_add hkn hkn) (Nat.le_add_right _ _))
  have high : sum1 (j + j + 1) (fun k => lk ((j + j + 1) + (j + j + 1)) 2 ((j + j + 1) + k)) = j + j + 1 := by
    apply sum1_one
    intro k hk hkn
    unfold lk rk
    apply ite_eq_right
    intro hle
    rw [rem_of_lt] at hle
    · rw [Nat.two_mul] at hle
      have a2 : (j + j + 1) + (j + j + 1) < ((j + j + 1) + k) + ((j + j + 1) + k) :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.lt_add_of_pos_right hk) (j + j + 1))
          (Nat.add_le_add_left (Nat.le_add_right (j + j + 1) k) ((j + j + 1) + k))
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le a2 hle)
    · show 2 * ((j + j + 1) + k) < (j + j + 1) + (j + j + 1) + ((j + j + 1) + (j + j + 1)) + 1
      rw [Nat.two_mul]
      apply Nat.lt_succ_of_le
      apply Nat.add_le_add <;> exact Nat.add_le_add_left hkn _
  rw [low, high, Nat.zero_add]

/-- 2 is not a square mod p = 8j + 5. -/
theorem two_nonres5 (j : Nat) (hp : Pr (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1)) :
    ¬ ∃ x, rem (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1) (x * x)
        = rem (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1) 2 := by
  intro hx
  have hnd : ¬ Dv (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1) 2 := fun hd =>
    not_dv_of_lt _ 2 (Nat.zero_lt_succ 1)
      (Nat.lt_succ_of_le (Nat.add_le_add (Nat.le_add_left 1 _) (Nat.le_add_left 1 _))) hd
  have g := (gauss_lemma ((j + j + 1) + (j + j + 1)) 2 hp hnd).mp hx
  rw [mu_two5, par_odd] at g
  exact Bool.noConfusion g

/-- **d = 2** (n = 2p, p = 8j + 5): N² = 2M⁴ + 8p²e⁴ forces p ∣ M and p ∣ e. -/
theorem desc2_5 (j : Nat) (hp : Pr (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1)) (N M e : Nat)
    (eq : N * N = 2 * q4 M + 8 * ((((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1) *
      (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1)) * q4 e) :
    Dv (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1) M ∧
      Dv (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1) e := by
  let h := (j + j + 1) + (j + j + 1)
  let P := h + h + 1
  have hP : 0 < P := Nat.zero_lt_succ _
  have hPP : 0 < P * P := Nat.mul_le_mul hP hP
  have dvPP : ∀ x, Dv P (x * (P * P)) := fun x => ⟨x * P, by rw [nmul_assoc]⟩
  have n2 : ¬ Dv P 2 := fun hd =>
    not_dv_of_lt _ 2 (Nat.zero_lt_succ 1)
      (Nat.lt_succ_of_le (Nat.add_le_add (Nat.le_add_left 1 _) (Nat.le_add_left 1 _))) hd
  have r1 : rem P (N * N) = rem P (2 * (M * M * (M * M))) := by
    rw [eq]
    apply rem_add_dv
    exact dv_mul_right _ _ (q4 e) (dv_mul_left 8 _ _ ⟨P, rfl⟩)
  have hM : Dv P M := dv_sq P M hp (nonres_dv h hp 2 N (M * M) (two_nonres5 j hp) r1)
  have hN : Dv P N := by
    apply dv_sq P N hp
    apply dv_of_rem_zero
    rw [r1]
    apply rem_zero_of_dv
    exact dv_mul_left _ _ _ (dv_mul_left _ _ _ (dv_mul_left _ _ _ hM))
  refine ⟨hM, ?_⟩
  cases hN with
  | intro c hc =>
    cases hM with
    | intro b hb =>
      have e1 : (P * P) * (c * c) = (P * P) * (2 * (q4 b * (P * P)) + 8 * q4 e) := by
        have l : N * N = (P * P) * (c * c) := by rw [hc, mul4, nmul_comm]
        have m : q4 M = q4 b * ((P * P) * (P * P)) := by
          unfold q4; rw [hb, mul4 b P b P, mul4 (b * b) (P * P) (b * b) (P * P)]
        rw [← l, eq, m]
        generalize P * P = Q
        generalize q4 b = X
        generalize q4 e = Y
        rw [nleft_distrib Q]
        have t1 : Q * (2 * (X * Q)) = 2 * (X * (Q * Q)) := by
          rw [← nmul_assoc Q 2, nmul_comm Q 2, nmul_assoc 2, ← nmul_assoc Q X Q, nmul_comm Q X,
            nmul_assoc X]
        have t2 : Q * (8 * Y) = 8 * Q * Y := by rw [← nmul_assoc, nmul_comm Q 8]
        rw [t1, t2]
      have e2 := Nat.eq_of_mul_eq_mul_left hPP e1
      have e8 : 8 * q4 e = 2 * ((2 * (e * e)) * (2 * (e * e))) := by
        unfold q4; rw [mul4 2 (e * e) 2 (e * e), ← nmul_assoc 2 (2 * 2)]
      have r2 : rem P (c * c) = rem P (2 * ((2 * (e * e)) * (2 * (e * e)))) := by
        rw [e2, e8, nadd_comm]
        apply rem_add_dv
        exact dv_mul_left _ _ _ (dvPP _)
      have d2 := nonres_dv h hp 2 c (2 * (e * e)) (two_nonres5 j hp) r2
      cases euclid _ 2 (e * e) hp d2 with
      | inl a => exact absurd a n2
      | inr a => exact dv_sq P e hp a

open Mod16 in
set_option maxHeartbeats 0 in
theorem tbl_2p (z w u v : Z16) (hu : u = Z16.r5 ∨ u = Z16.r13) (hzw : odd16 z = true ∨ odd16 w = true) :
    (Z16.r2.mul (p4 z)).add (Z16.r8.mul (p4 w)) ≠ u.mul (v.mul v) := by
  cases hu with
  | inl h => subst h; cases hzw with
    | inl hz => cases z <;> first | exact Bool.noConfusion hz | (cases w <;> cases v <;> (intro e; exact Z16.noConfusion e))
    | inr hw => cases w <;> first | exact Bool.noConfusion hw | (cases z <;> cases v <;> (intro e; exact Z16.noConfusion e))
  | inr h => subst h; cases hzw with
    | inl hz => cases z <;> first | exact Bool.noConfusion hz | (cases w <;> cases v <;> (intro e; exact Z16.noConfusion e))
    | inr hw => cases w <;> first | exact Bool.noConfusion hw | (cases z <;> cases v <;> (intro e; exact Z16.noConfusion e))

open Mod16 in
theorem r16_P (j : Nat) :
    r16 (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1) = Z16.r5 ∨
    r16 (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1) = Z16.r13 := by
  repeat rw [r16_add]
  cases r16 j <;> first | exact Or.inl rfl | exact Or.inr rfl

open Mod16 in
/-- **d = 2p** (n = 2p, p = 8j + 5): N² = 2p M⁴ + 8p e⁴ forces M and e both even. -/
theorem desc2p_5 (j : Nat) (hp : Pr (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1)) (N M e : Nat)
    (eq : N * N = (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1) * (2 * Mod16.q4 M + 8 * Mod16.q4 e)) :
    odd16 (r16 M) = false ∧ odd16 (r16 e) = false := by
  let P := ((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1
  have hN : Dv P N := dv_sq P N hp ⟨2 * Mod16.q4 M + 8 * Mod16.q4 e, by rw [eq, nmul_comm]⟩
  cases cancel_square P N _ (Nat.zero_lt_succ _) hN eq with
  | intro c hc =>
    have k := congrArg r16 hc
    rw [r16_mul P (c * c), r16_mul c c, r16_add (2 * Mod16.q4 M) (8 * Mod16.q4 e), r16_mul 2, r16_mul 8,
      r16_q4, r16_q4] at k
    have k' : (Z16.r2.mul (p4 (r16 M))).add (Z16.r8.mul (p4 (r16 e))) = (r16 P).mul ((r16 c).mul (r16 c)) := k.symm
    cases hM : odd16 (r16 M) with
    | true => exact absurd k' (tbl_2p _ _ _ _ (r16_P j) (Or.inl hM))
    | false =>
      cases he : odd16 (r16 e) with
      | true => exact absurd k' (tbl_2p _ _ _ _ (r16_P j) (Or.inr he))
      | false => exact ⟨rfl, rfl⟩

end Congruent2p

#print axioms Congruent2p.mu_two5
#print axioms Congruent2p.two_nonres5
#print axioms Congruent2p.desc2_5
#print axioms Congruent2p.tbl_2p
#print axioms Congruent2p.r16_P
#print axioms Congruent2p.desc2p_5
