/-
  bsd/Congruent2pP.lean — T39 cycle 27: the class d = p of the descent for n = 2p, p ≡ 5 (mod 8):
  N² = pM⁴ + 16p e⁴ forces M and e both even (no primitive solution).

  Lean 4 core plus bsd/Congruent2p and bsd/Mod16.
    val16, r16_spec        n = 16q + (residue of n), constructively
    even_of_r16            r16 M even ⇒ M = 2M'
    four_of_r16            r16 c ∈ {0, 4, 8, 12} ⇒ c = 4c'
    sq_unit_zero           u ∈ {5, 13}, u·v² ≡ 0 (mod 16) ⇒ v ∈ {0, 4, 8, 12}
    descP_5                the class d = p
-/
import bsd.Congruent2p

namespace Congruent2pP
open FTAChain FrobChain QRChain ESChain BSDChain CongruentDescent Mod16
def val16 : Z16 → Nat
  | Z16.r0 => 0
  | Z16.r1 => 1
  | Z16.r2 => 2
  | Z16.r3 => 3
  | Z16.r4 => 4
  | Z16.r5 => 5
  | Z16.r6 => 6
  | Z16.r7 => 7
  | Z16.r8 => 8
  | Z16.r9 => 9
  | Z16.r10 => 10
  | Z16.r11 => 11
  | Z16.r12 => 12
  | Z16.r13 => 13
  | Z16.r14 => 14
  | Z16.r15 => 15

theorem r16_spec : ∀ n, ∃ q, n = 16 * q + val16 (r16 n)
  | 0 => ⟨0, rfl⟩
  | n + 1 => by
    cases r16_spec n with
    | intro q hq =>
      show ∃ q', n + 1 = 16 * q' + val16 ((r16 n).add Z16.r1)
      revert hq
      cases r16 n with
      | r0 => intro hq; exact ⟨q, by rw [hq]; rfl⟩
      | r1 => intro hq; exact ⟨q, by rw [hq]; rfl⟩
      | r2 => intro hq; exact ⟨q, by rw [hq]; rfl⟩
      | r3 => intro hq; exact ⟨q, by rw [hq]; rfl⟩
      | r4 => intro hq; exact ⟨q, by rw [hq]; rfl⟩
      | r5 => intro hq; exact ⟨q, by rw [hq]; rfl⟩
      | r6 => intro hq; exact ⟨q, by rw [hq]; rfl⟩
      | r7 => intro hq; exact ⟨q, by rw [hq]; rfl⟩
      | r8 => intro hq; exact ⟨q, by rw [hq]; rfl⟩
      | r9 => intro hq; exact ⟨q, by rw [hq]; rfl⟩
      | r10 => intro hq; exact ⟨q, by rw [hq]; rfl⟩
      | r11 => intro hq; exact ⟨q, by rw [hq]; rfl⟩
      | r12 => intro hq; exact ⟨q, by rw [hq]; rfl⟩
      | r13 => intro hq; exact ⟨q, by rw [hq]; rfl⟩
      | r14 => intro hq; exact ⟨q, by rw [hq]; rfl⟩
      | r15 => intro hq; exact ⟨q + 1, by rw [hq]; rfl⟩

theorem even_of_r16 (M : Nat) (h : odd16 (r16 M) = false) : ∃ M', M = 2 * M' := by
  cases r16_spec M with
  | intro q hq =>
    revert h hq
    cases r16 M with
    | r0 => intro h hq; exact ⟨8 * q + 0, by rw [hq]; show 16 * q + 0 = 2 * (8 * q + 0); rw [Nat.left_distrib, ← nmul_assoc]⟩
    | r1 => intro h hq; exact Bool.noConfusion h
    | r2 => intro h hq; exact ⟨8 * q + 1, by rw [hq]; show 16 * q + 2 = 2 * (8 * q + 1); rw [Nat.left_distrib, ← nmul_assoc]⟩
    | r3 => intro h hq; exact Bool.noConfusion h
    | r4 => intro h hq; exact ⟨8 * q + 2, by rw [hq]; show 16 * q + 4 = 2 * (8 * q + 2); rw [Nat.left_distrib, ← nmul_assoc]⟩
    | r5 => intro h hq; exact Bool.noConfusion h
    | r6 => intro h hq; exact ⟨8 * q + 3, by rw [hq]; show 16 * q + 6 = 2 * (8 * q + 3); rw [Nat.left_distrib, ← nmul_assoc]⟩
    | r7 => intro h hq; exact Bool.noConfusion h
    | r8 => intro h hq; exact ⟨8 * q + 4, by rw [hq]; show 16 * q + 8 = 2 * (8 * q + 4); rw [Nat.left_distrib, ← nmul_assoc]⟩
    | r9 => intro h hq; exact Bool.noConfusion h
    | r10 => intro h hq; exact ⟨8 * q + 5, by rw [hq]; show 16 * q + 10 = 2 * (8 * q + 5); rw [Nat.left_distrib, ← nmul_assoc]⟩
    | r11 => intro h hq; exact Bool.noConfusion h
    | r12 => intro h hq; exact ⟨8 * q + 6, by rw [hq]; show 16 * q + 12 = 2 * (8 * q + 6); rw [Nat.left_distrib, ← nmul_assoc]⟩
    | r13 => intro h hq; exact Bool.noConfusion h
    | r14 => intro h hq; exact ⟨8 * q + 7, by rw [hq]; show 16 * q + 14 = 2 * (8 * q + 7); rw [Nat.left_distrib, ← nmul_assoc]⟩
    | r15 => intro h hq; exact Bool.noConfusion h

theorem four_of_r16 (c : Nat) (h : r16 c = Z16.r0 ∨ r16 c = Z16.r4 ∨ r16 c = Z16.r8 ∨ r16 c = Z16.r12) :
    ∃ c', c = 4 * c' := by
  cases r16_spec c with
  | intro q hq =>
    revert h hq
    cases r16 c with
    | r0 => intro h hq; exact ⟨4 * q + 0, by rw [hq]; show 16 * q + 0 = 4 * (4 * q + 0); rw [Nat.left_distrib, ← nmul_assoc]⟩
    | r1 => intro h hq; exact absurd h (by intro hh; cases hh with | inl e => exact Z16.noConfusion e | inr hh => cases hh with | inl e => exact Z16.noConfusion e | inr hh => cases hh with | inl e => exact Z16.noConfusion e | inr e => exact Z16.noConfusion e)
    | r2 => intro h hq; exact absurd h (by intro hh; cases hh with | inl e => exact Z16.noConfusion e | inr hh => cases hh with | inl e => exact Z16.noConfusion e | inr hh => cases hh with | inl e => exact Z16.noConfusion e | inr e => exact Z16.noConfusion e)
    | r3 => intro h hq; exact absurd h (by intro hh; cases hh with | inl e => exact Z16.noConfusion e | inr hh => cases hh with | inl e => exact Z16.noConfusion e | inr hh => cases hh with | inl e => exact Z16.noConfusion e | inr e => exact Z16.noConfusion e)
    | r4 => intro h hq; exact ⟨4 * q + 1, by rw [hq]; show 16 * q + 4 = 4 * (4 * q + 1); rw [Nat.left_distrib, ← nmul_assoc]⟩
    | r5 => intro h hq; exact absurd h (by intro hh; cases hh with | inl e => exact Z16.noConfusion e | inr hh => cases hh with | inl e => exact Z16.noConfusion e | inr hh => cases hh with | inl e => exact Z16.noConfusion e | inr e => exact Z16.noConfusion e)
    | r6 => intro h hq; exact absurd h (by intro hh; cases hh with | inl e => exact Z16.noConfusion e | inr hh => cases hh with | inl e => exact Z16.noConfusion e | inr hh => cases hh with | inl e => exact Z16.noConfusion e | inr e => exact Z16.noConfusion e)
    | r7 => intro h hq; exact absurd h (by intro hh; cases hh with | inl e => exact Z16.noConfusion e | inr hh => cases hh with | inl e => exact Z16.noConfusion e | inr hh => cases hh with | inl e => exact Z16.noConfusion e | inr e => exact Z16.noConfusion e)
    | r8 => intro h hq; exact ⟨4 * q + 2, by rw [hq]; show 16 * q + 8 = 4 * (4 * q + 2); rw [Nat.left_distrib, ← nmul_assoc]⟩
    | r9 => intro h hq; exact absurd h (by intro hh; cases hh with | inl e => exact Z16.noConfusion e | inr hh => cases hh with | inl e => exact Z16.noConfusion e | inr hh => cases hh with | inl e => exact Z16.noConfusion e | inr e => exact Z16.noConfusion e)
    | r10 => intro h hq; exact absurd h (by intro hh; cases hh with | inl e => exact Z16.noConfusion e | inr hh => cases hh with | inl e => exact Z16.noConfusion e | inr hh => cases hh with | inl e => exact Z16.noConfusion e | inr e => exact Z16.noConfusion e)
    | r11 => intro h hq; exact absurd h (by intro hh; cases hh with | inl e => exact Z16.noConfusion e | inr hh => cases hh with | inl e => exact Z16.noConfusion e | inr hh => cases hh with | inl e => exact Z16.noConfusion e | inr e => exact Z16.noConfusion e)
    | r12 => intro h hq; exact ⟨4 * q + 3, by rw [hq]; show 16 * q + 12 = 4 * (4 * q + 3); rw [Nat.left_distrib, ← nmul_assoc]⟩
    | r13 => intro h hq; exact absurd h (by intro hh; cases hh with | inl e => exact Z16.noConfusion e | inr hh => cases hh with | inl e => exact Z16.noConfusion e | inr hh => cases hh with | inl e => exact Z16.noConfusion e | inr e => exact Z16.noConfusion e)
    | r14 => intro h hq; exact absurd h (by intro hh; cases hh with | inl e => exact Z16.noConfusion e | inr hh => cases hh with | inl e => exact Z16.noConfusion e | inr hh => cases hh with | inl e => exact Z16.noConfusion e | inr e => exact Z16.noConfusion e)
    | r15 => intro h hq; exact absurd h (by intro hh; cases hh with | inl e => exact Z16.noConfusion e | inr hh => cases hh with | inl e => exact Z16.noConfusion e | inr hh => cases hh with | inl e => exact Z16.noConfusion e | inr e => exact Z16.noConfusion e)

theorem sq_unit_zero (u v : Z16) (hu : u = Z16.r5 ∨ u = Z16.r13) (h : u.mul (v.mul v) = Z16.r0) :
    v = Z16.r0 ∨ v = Z16.r4 ∨ v = Z16.r8 ∨ v = Z16.r12 := by
  cases hu with
  | inl e => subst e; revert h; cases v <;> intro h <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) | exact Z16.noConfusion h
  | inr e => subst e; revert h; cases v <;> intro h <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) | exact Z16.noConfusion h

theorem q4_two (x : Nat) : Mod16.q4 (2 * x) = 16 * Mod16.q4 x := by
  unfold Mod16.q4
  rw [mul4 2 x 2 x, mul4 (2 * 2) (x * x) (2 * 2) (x * x)]

theorem zero_mul16 (z : Z16) : Z16.r0.mul z = Z16.r0 := by cases z <;> rfl

/-- **d = p** (n = 2p, p = 8j + 5): N² = p M⁴ + 16p e⁴ forces M and e both even. -/
theorem descP_5 (j : Nat) (hp : Pr (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1)) (N M e : Nat)
    (eq : N * N = (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1) * (Mod16.q4 M + 16 * Mod16.q4 e)) :
    odd16 (r16 M) = false ∧ odd16 (r16 e) = false := by
  let P := ((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1
  have hu := Congruent2p.r16_P j
  have hN : Dv P N := dv_sq P N hp ⟨Mod16.q4 M + 16 * Mod16.q4 e, by rw [eq, nmul_comm]⟩
  cases cancel_square P N _ (Nat.zero_lt_succ _) hN eq with
  | intro c hc =>
    have hM : odd16 (r16 M) = false := by
      cases h : odd16 (r16 M) with
      | false => rfl
      | true => exact absurd hc.symm (case_odd M e c P h hu)
    refine ⟨hM, ?_⟩
    cases even_of_r16 M hM with
    | intro M2 hM2 =>
      have h16 : P * (c * c) = 16 * (Mod16.q4 M2 + Mod16.q4 e) := by
        rw [hc, hM2, q4_two, Nat.left_distrib]
      have k := congrArg r16 h16
      rw [r16_mul P (c * c), r16_mul 16] at k
      have k0 : (r16 P).mul (r16 (c * c)) = Z16.r0 := by rw [k]; exact zero_mul16 _
      rw [r16_mul c c] at k0
      cases four_of_r16 c (sq_unit_zero _ _ hu k0) with
      | intro c2 hc2 =>
        have h' : 16 * (P * (c2 * c2)) = 16 * (Mod16.q4 M2 + Mod16.q4 e) := by
          rw [← h16, hc2, mul4 4 c2 4 c2, ← nmul_assoc P (4 * 4), nmul_comm P (4 * 4), nmul_assoc]
        have h2 := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 15) h'
        cases he : odd16 (r16 e) with
        | false => rfl
        | true => exact absurd h2.symm (case_reduced M2 e c2 P he hu)

end Congruent2pP

#print axioms Congruent2pP.r16_spec
#print axioms Congruent2pP.even_of_r16
#print axioms Congruent2pP.four_of_r16
#print axioms Congruent2pP.sq_unit_zero
#print axioms Congruent2pP.q4_two
#print axioms Congruent2pP.zero_mul16
#print axioms Congruent2pP.descP_5
