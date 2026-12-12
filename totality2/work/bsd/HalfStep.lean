/-
  bsd/HalfStep.lean — T39 goal G906a4-3d2d-2c: one halving step of the descent with heights. Let P = (u/d², ·) be a
  point of y² = x³ − n²x in lowest terms (s·u + t·d = 1, d > 0) with trivial 2-descent image: u = α², u − nd² = β²,
  u + nd² = γ², α ≠ 0. Then the half point R (bsd/HalfInt) has a reduced integer model (p/D², r/D³) with
      gcd(p, D) = 1,  r² = p(p² − n²D⁴),  p² ≤ 8n⁴·|α|,  D⁴ ≤ 8n⁴·|α|   (|α|² = u),
  so H(R)⁴ ≤ (8n⁴)²·H(P): bsd/RedPt (reduction), HalfInt.half_dbl divided by λ³ (α·2rD = N_R·d), bsd/DblRed2.
    dbl_eq, step_signed, half_step
  Lean 4 core plus bsd/HalfInt, bsd/RedPt, bsd/DblRed2.
-/
import bsd.HalfInt
import bsd.RedPt
import bsd.DblRed2

namespace HalfStep
open DetChain NSChain LibGcd LibInt IntOrd DyadicLarge

/-- half_dbl divided by λ³: α·(2rD) = (p² + n²D⁴)·d. -/
theorem dbl_eq (α n p r L Dd : Int) (hL : L ≠ 0)
    (h : (L * L * p) * (L * L * p) + n * n * ((L * Dd) * (L * Dd) * ((L * Dd) * (L * Dd))) = 2 * α * (L * L * L * r)) :
    α * (2 * r * Dd) = (p * p + n * n * (Dd * Dd * (Dd * Dd))) * (L * Dd) := by
  have L3 : L * L * L ≠ 0 := fun e =>
    match int_noZD _ _ e with
    | Or.inl h1 => match int_noZD _ _ h1 with
      | Or.inl h2 => hL h2
      | Or.inr h2 => hL h2
    | Or.inr h1 => hL h1
  apply CopReduce.int_cancel L3
  calc L * L * L * (α * (2 * r * Dd)) = Dd * (2 * α * (L * L * L * r)) := by lib_int
    _ = Dd * ((L * L * p) * (L * L * p) + n * n * ((L * Dd) * (L * Dd) * ((L * Dd) * (L * Dd)))) := by rw [h]
    _ = L * L * L * ((p * p + n * n * (Dd * Dd * (Dd * Dd))) * (L * Dd)) := by lib_int

/-- The height bounds with the sign of α fixed: A = ±α ≥ 0, v = ±r. -/
theorem step_signed (p D v A n sA tB s t : Int) (B : Int) (c : Nat) (hb : s * p + t * D = 1)
    (hv : v * v = p * (p * p - n * n * (D * D * (D * D)))) (hP : sA * A + tB * B = 1) (hAn : NN A) (hA0 : A ≠ 0)
    (hB0 : B ≠ 0) (hx : A * (2 * v * D) = (p * p + n * n * (D * D * (D * D))) * B)
    (hc : 8 * (n * n * (n * n)) = Int.ofNat c) (hc0 : 0 < c) (hn : Le intR intCone intR.one (intR.mul n n)) :
    Le intR intCone (p * p) (intR.mul (8 * (n * n * (n * n))) A) ∧
      Le intR intCone ((D * D) * (D * D)) (intR.mul (8 * (n * n * (n * n))) A) :=
  ⟨DblRed2.dbl_lin_u p D n v s t A B sA tB c hb hv hP hAn hA0 hB0 hx hc hc0,
   DblRed2.dbl_lin_d p D n v s t A B sA tB c hb hv hP hAn hA0 hB0 hx hc hc0 hn⟩

/-- **One halving step with heights.** -/
theorem half_step (u α β γ n s t : Int) (d : Nat) (c : Nat) (hd : 0 < d)
    (hb : s * u + t * Int.ofNat d = 1) (hα : α * α = u) (hα0 : α ≠ 0)
    (hβ : β * β = α * α - n * (Int.ofNat d * Int.ofNat d)) (hγ : γ * γ = α * α + n * (Int.ofNat d * Int.ofNat d))
    (hc : 8 * (n * n * (n * n)) = Int.ofNat c) (hc0 : 0 < c) (hn : Le intR intCone intR.one (intR.mul n n)) :
    ∃ (p r : Int) (D : Nat) (s' t' A : Int), 0 < D ∧ s' * p + t' * Int.ofNat D = 1 ∧
      r * r = p * (p * p - n * n * (Int.ofNat D * Int.ofNat D * (Int.ofNat D * Int.ofNat D))) ∧
      NN A ∧ A * A = u ∧
      Le intR intCone (p * p) (intR.mul (8 * (n * n * (n * n))) A) ∧
      Le intR intCone ((Int.ofNat D * Int.ofNat D) * (Int.ofNat D * Int.ofNat D)) (intR.mul (8 * (n * n * (n * n))) A) := by
  have heq := HalfInt.half_on α β γ n (Int.ofNat d) hβ hγ
  obtain ⟨L, D, p, r, a, b, hL, hD, hdl, hW, hZ, hbz, hcur⟩ := RedPt.red_pt _ _ n d hd heq
  have hdbl := HalfInt.half_dbl α β γ n (Int.ofNat d) hβ hγ
  have hLne : Int.ofNat L ≠ 0 := RedPt.ne_of_pos hL
  have hdD : Int.ofNat d = Int.ofNat L * Int.ofNat D := by rw [hdl]; rfl
  rw [hW, hZ, hdD, RedPt.cast_mul, RedPt.cast_mul, RedPt.cast_mul] at hdbl
  have hx := dbl_eq α n p r (Int.ofNat L) (Int.ofNat D) hLne hdbl
  rw [← hdD] at hx
  have hB0 : Int.ofNat d ≠ 0 := RedPt.ne_of_pos hd
  have hPz : (s * α) * α + t * Int.ofNat d = 1 := by rw [← hb, ← hα]; lib_int
  cases nn_or_neg α with
  | inl hpos =>
    have st := step_signed p (Int.ofNat D) r α n (s * α) t b (a * Int.ofNat D) (Int.ofNat d) c hbz hcur hPz hpos hα0
      hB0 hx hc hc0 hn
    exact ⟨p, r, D, b, a * Int.ofNat D, α, hD, hbz, hcur, hpos, hα, st.1, st.2⟩
  | inr hneg =>
    have hA0 : -α ≠ 0 := fun e => hα0 (by rw [show α = -(-α) by lib_int, e]; rfl)
    have hv : (-r) * (-r) = p * (p * p - n * n * (Int.ofNat D * Int.ofNat D * (Int.ofNat D * Int.ofNat D))) := by
      rw [← hcur]; lib_int
    have hP' : (-(s * α)) * (-α) + t * Int.ofNat d = 1 := by rw [← hPz]; lib_int
    have hx' : (-α) * (2 * (-r) * Int.ofNat D)
        = (p * p + n * n * (Int.ofNat D * Int.ofNat D * (Int.ofNat D * Int.ofNat D))) * Int.ofNat d := by
      rw [← hx]; lib_int
    have st := step_signed p (Int.ofNat D) (-r) (-α) n (-(s * α)) t b (a * Int.ofNat D) (Int.ofNat d) c hbz hv hP'
      hneg hA0 hB0 hx' hc hc0 hn
    exact ⟨p, r, D, b, a * Int.ofNat D, -α, hD, hbz, hcur, hneg, by rw [← hα]; lib_int, st.1, st.2⟩

end HalfStep

#print axioms HalfStep.dbl_eq
#print axioms HalfStep.step_signed
#print axioms HalfStep.half_step
