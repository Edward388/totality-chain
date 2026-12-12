/-
  bsd/Genocchi2.lean — T39 cycle 81: Genocchi family n = pq, p ≡ q ≡ 3 (mod 8), piece (2): the class d = 2 on
  E' : y² = x³ + 4n²x.

  Lean 4 core plus bsd/CongruentFamily (two_nonres, nonres_dv, dv_sq, q4). p = 8j + 3:
    desc2_w     N² = 2M⁴ + 2p²w²  ⇒  p ∣ M and p ∣ w          (2 is a non-residue mod p, twice)
    desc2_pq    N² = 2M⁴ + 2(pq)²e⁴, p ∤ q  ⇒  p ∣ M and p ∣ e
  So d = 2 has no solution with p ∤ gcd(M, e): the class dies at p (one level below mod p²).
-/
import bsd.CongruentFamily
import lib.Semi

namespace Genocchi2
open FTAChain FrobChain QRChain ESChain BSDChain CongruentDescent CongruentFamily

theorem desc2_w (j : Nat) (hp : Pr ((j + j + (j + j) + 1) + (j + j + (j + j) + 1) + 1)) (N M w : Nat)
    (eq : N * N = 2 * q4 M + 2 * (((j + j + (j + j) + 1) + (j + j + (j + j) + 1) + 1) *
      ((j + j + (j + j) + 1) + (j + j + (j + j) + 1) + 1)) * (w * w)) :
    Dv ((j + j + (j + j) + 1) + (j + j + (j + j) + 1) + 1) M ∧
      Dv ((j + j + (j + j) + 1) + (j + j + (j + j) + 1) + 1) w := by
  let h := j + j + (j + j) + 1
  let P := h + h + 1
  have hP : 0 < P := Nat.zero_lt_succ _
  have hPP : 0 < P * P := Nat.mul_le_mul hP hP
  have dvPP : ∀ x, Dv P (x * (P * P)) := fun x => ⟨x * P, by rw [nmul_assoc]⟩
  have r1 : rem P (N * N) = rem P (2 * (M * M * (M * M))) := by
    rw [eq]
    apply rem_add_dv
    exact dv_mul_right _ _ (w * w) (dv_mul_left 2 _ _ ⟨P, rfl⟩)
  have hM : Dv P M := dv_sq P M hp (nonres_dv h hp 2 N (M * M) (two_nonres j hp) r1)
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
      have e1 : (P * P) * (c * c) = (P * P) * (2 * (q4 b * (P * P)) + 2 * (w * w)) := by
        have l : N * N = (P * P) * (c * c) := by rw [hc, mul4, nmul_comm]
        have m : q4 M = q4 b * ((P * P) * (P * P)) := by
          unfold q4; rw [hb, mul4 b P b P, mul4 (b * b) (P * P) (b * b) (P * P)]
        rw [← l, eq, m]
        generalize P * P = Q
        generalize q4 b = X
        generalize w * w = Y
        rw [nleft_distrib Q]
        have t1 : Q * (2 * (X * Q)) = 2 * (X * (Q * Q)) := by
          rw [← nmul_assoc Q 2, nmul_comm Q 2, nmul_assoc 2, ← nmul_assoc Q X Q, nmul_comm Q X,
            nmul_assoc X]
        have t2 : Q * (2 * Y) = 2 * Q * Y := by rw [← nmul_assoc, nmul_comm Q 2]
        rw [t1, t2]
      have e2 := Nat.eq_of_mul_eq_mul_left hPP e1
      have r2 : rem P (c * c) = rem P (2 * (w * w)) := by
        rw [e2, nadd_comm]
        apply rem_add_dv
        exact dv_mul_left _ _ _ (dvPP _)
      exact nonres_dv h hp 2 c w (two_nonres j hp) r2

/-- **d = 2 for n = pq.** -/
theorem desc2_pq (j q : Nat) (hp : Pr ((j + j + (j + j) + 1) + (j + j + (j + j) + 1) + 1))
    (hne : ¬ Dv ((j + j + (j + j) + 1) + (j + j + (j + j) + 1) + 1) q) (N M e : Nat)
    (eq : N * N = 2 * q4 M + 2 * ((((j + j + (j + j) + 1) + (j + j + (j + j) + 1) + 1) * q) *
      (((j + j + (j + j) + 1) + (j + j + (j + j) + 1) + 1) * q)) * q4 e) :
    Dv ((j + j + (j + j) + 1) + (j + j + (j + j) + 1) + 1) M ∧
      Dv ((j + j + (j + j) + 1) + (j + j + (j + j) + 1) + 1) e := by
  let P := (j + j + (j + j) + 1) + (j + j + (j + j) + 1) + 1
  have eq' : N * N = 2 * q4 M + 2 * (P * P) * ((q * (e * e)) * (q * (e * e))) := by
    have key : ∀ A : Nat, 2 * q4 M + 2 * ((A * q) * (A * q)) * q4 e
        = 2 * q4 M + 2 * (A * A) * ((q * (e * e)) * (q * (e * e))) := fun A => by unfold q4; lib_nat
    rw [eq]; exact key P
  have ⟨hM, hw⟩ := desc2_w j hp N M (q * (e * e)) eq'
  refine ⟨hM, ?_⟩
  cases euclid _ _ _ hp hw with
  | inl d => exact absurd d hne
  | inr d => exact dv_sq P e hp d

end Genocchi2

#print axioms Genocchi2.desc2_w
#print axioms Genocchi2.desc2_pq
