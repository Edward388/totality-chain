/-
  bsd/Congruent2pF.lean — T39 cycle 32: the E-side classes ±p for n = 2p, p ≡ 5 (mod 8), and the family.

  Lean 4 core plus bsd/Congruent2pE.
    sq_dich      x² ≡ y² (mod p) ⇒ x ≡ y or x ≡ −y  (p ∣ (x + (p−1)y)(x + y))
    fourth_both  M⁴ ≡ 4e⁴ (mod p) ⇒ p ∣ M and p ∣ e   (both 2 and −2 are non-residues)
    descEp       d = p : N² + 4p e⁴ = p M⁴ ⇒ p ∣ M and p ∣ e
    descEmp      d = −p: N² + p M⁴ = 4p e⁴ ⇒ p ∣ M and p ∣ e
  With cycles 24, 27, 30: for n = 2p, p ≡ 5 (mod 8), every non-trivial class of both descent maps
  except those of the 2-torsion is excluded: #α(E) = 4 ({1, −1, 2p, −2p}), #α'(E') = 1, so with the
  cited exact sequence rank E_{2p}(Q) = log₂(4·1/4) = 0.
-/
import bsd.Congruent2pE

namespace Congruent2pF
open FTAChain FrobChain QRChain ESChain BSDChain CongruentDescent CongruentFamily Congruent2p Congruent2pE

theorem nmid4 (a b c d : Nat) : a + b + (c + d) = a + c + (b + d) := by
  rw [nadd_assoc, ← nadd_assoc b, nadd_comm b c, nadd_assoc c, ← nadd_assoc a]

theorem expand (c x y : Nat) : (x + c * y) * (x + y) = (x * x + c * (y * y)) + x * y * (c + 1) := by
  rw [nright_distrib, nleft_distrib, nleft_distrib]
  have t1 : c * y * x = x * y * c := by rw [nmul_comm (c * y) x, ← nmul_assoc, nmul_comm (x * c) y,
    ← nmul_assoc, nmul_comm y x]
  have t2 : c * y * y = c * (y * y) := nmul_assoc c y y
  rw [t1, t2]
  show x * x + x * y + (x * y * c + c * (y * y)) = x * x + c * (y * y) + (x * y * c + x * y)
  rw [nadd_comm (x * y * c) (c * (y * y)), nmid4, nadd_comm (x * y) (x * y * c)]

/-- x² ≡ y² ⇒ p ∣ x + (p−1)y (x ≡ y) or p ∣ x + y (x ≡ −y). -/
theorem sq_dich (h : Nat) (hp : Pr (h + h + 1)) (x y : Nat)
    (e : rem (h + h + 1) (x * x) = rem (h + h + 1) (y * y)) :
    Dv (h + h + 1) (x + (h + h) * y) ∨ Dv (h + h + 1) (x + y) := by
  apply euclid _ _ _ hp
  apply dv_of_rem_zero
  rw [expand, rem_add_dv (h + h) _ _ (dv_mul_left _ _ _ (dv_refl _))]
  -- x² + (p−1)y² ≡ y² + (p−1)y² = p y² ≡ 0
  rw [rem_add_congr (h + h) _ _ _ e]
  have : y * y + (h + h) * (y * y) = (y * y) * (h + h + 1) + 0 := by
    rw [Nat.add_zero, nadd_comm, nmul_comm (y * y)]; exact (Nat.succ_mul _ _).symm
  rw [this, rem_add_mul]; rfl

/-- M⁴ ≡ 4e⁴ (mod p = 8j + 5) ⇒ p ∣ M and p ∣ e. -/
theorem fourth_both (j : Nat) (hp : Pr (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1)) (M e : Nat)
    (r : rem (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1) (q4 M)
      = rem (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1) (4 * q4 e)) :
    Dv (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1) M ∧
      Dv (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1) e := by
  let h := (j + j + 1) + (j + j + 1)
  let P := h + h + 1
  have n2 : ¬ Dv P 2 := fun hd =>
    not_dv_of_lt _ 2 (Nat.zero_lt_succ 1)
      (Nat.lt_succ_of_le (Nat.add_le_add (Nat.le_add_left 1 _) (Nat.le_add_left 1 _))) hd
  have e4 : 4 * q4 e = (2 * (e * e)) * (2 * (e * e)) := by
    unfold q4; rw [mul4 2 (e * e) 2 (e * e)]
  rw [e4] at r
  have hE : Dv P e := by
    cases sq_dich h hp (M * M) (2 * (e * e)) r with
    | inl d =>
      -- M² ≡ 2e²
      have r2 : rem P (M * M) = rem P (2 * (e * e)) := by
        apply rem_cancel_add (h + h) _ _ ((h + h) * (2 * (e * e)))
        rw [rem_zero_of_dv _ _ d]
        have : 2 * (e * e) + (h + h) * (2 * (e * e)) = (2 * (e * e)) * (h + h + 1) + 0 := by
          rw [Nat.add_zero, nadd_comm, nmul_comm (2 * (e * e))]; exact (Nat.succ_mul _ _).symm
        rw [this, rem_add_mul]; rfl
      have d2 := nonres_dv h hp 2 M e (two_nonres5 j hp) r2
      exact d2
    | inr d =>
      -- M² ≡ −2e² = 2(p−1)e²
      have s1 := shift_neg h (M * M) (2 * (e * e)) (rem_zero_of_dv _ _ d)
      have e3 : (h + h) * (2 * (e * e)) = (2 * (h + h)) * (e * e) := by
        rw [← nmul_assoc, nmul_comm (h + h) 2]
      rw [e3] at s1
      exact nonres_dv h hp _ M e (neg2_nonres5 j hp) s1
  refine ⟨?_, hE⟩
  apply dv_q4 _ M hp
  apply dv_of_rem_zero
  unfold q4 at r ⊢
  rw [r]
  apply rem_zero_of_dv
  exact dv_mul_left _ _ _ (dv_mul_left _ _ _ (dv_mul_left _ _ _ hE))

/-- **E-side d = p**: N² + 4p e⁴ = p M⁴ ⇒ p ∣ M and p ∣ e. -/
theorem descEp (j : Nat) (hp : Pr (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1)) (N M e : Nat)
    (eq : N * N + (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1) * (4 * q4 e)
      = (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1) * q4 M) :
    Dv (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1) M ∧
      Dv (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1) e := by
  let h := (j + j + 1) + (j + j + 1)
  let P := h + h + 1
  have hP : 0 < P := Nat.zero_lt_succ _
  have dNN : Dv P (N * N) :=
    dv_sub (h + h) (P * (4 * q4 e)) (N * N) (dv_mul_right _ _ _ (dv_refl _))
      (by rw [nadd_comm (P * (4 * q4 e)) (N * N), eq]; exact dv_mul_right _ _ _ (dv_refl _))
  cases dv_sq P N hp dNN with
  | intro c hc =>
    have e1 : P * (P * (c * c) + 4 * q4 e) = P * q4 M := by
      rw [nleft_distrib, ← eq, hc, mul4 c P c P, ← nmul_assoc P P (c * c), nmul_comm (P * P) (c * c)]
    have e2 := Nat.eq_of_mul_eq_mul_left hP e1
    apply fourth_both j hp M e
    rw [← e2, nadd_comm (P * (c * c)) (4 * q4 e)]
    exact rem_add_dv (h + h) _ _ (dv_mul_right _ _ _ (dv_refl _))

/-- **E-side d = −p**: N² + p M⁴ = 4p e⁴ ⇒ p ∣ M and p ∣ e. -/
theorem descEmp (j : Nat) (hp : Pr (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1)) (N M e : Nat)
    (eq : N * N + (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1) * q4 M
      = (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1) * (4 * q4 e)) :
    Dv (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1) M ∧
      Dv (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1) e := by
  let h := (j + j + 1) + (j + j + 1)
  let P := h + h + 1
  have hP : 0 < P := Nat.zero_lt_succ _
  have dNN : Dv P (N * N) :=
    dv_sub (h + h) (P * q4 M) (N * N) (dv_mul_right _ _ _ (dv_refl _))
      (by rw [nadd_comm (P * q4 M) (N * N), eq]; exact dv_mul_right _ _ _ (dv_refl _))
  cases dv_sq P N hp dNN with
  | intro c hc =>
    have e1 : P * (P * (c * c) + q4 M) = P * (4 * q4 e) := by
      rw [nleft_distrib, ← eq, hc, mul4 c P c P, ← nmul_assoc P P (c * c), nmul_comm (P * P) (c * c)]
    have e2 := Nat.eq_of_mul_eq_mul_left hP e1
    apply fourth_both j hp M e
    rw [← e2, nadd_comm (P * (c * c)) (q4 M)]
    exact (rem_add_dv (h + h) _ _ (dv_mul_right _ _ _ (dv_refl _))).symm

end Congruent2pF

#print axioms Congruent2pF.nmid4
#print axioms Congruent2pF.expand
#print axioms Congruent2pF.sq_dich
#print axioms Congruent2pF.fourth_both
#print axioms Congruent2pF.descEp
#print axioms Congruent2pF.descEmp
