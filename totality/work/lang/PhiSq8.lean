/-
  lang/PhiSq8 — T43, cycle 536: the squarefree induction with the residue of F mod 8:
  y ≡ 4 (mod 8) ⇒ F ≡ 5 (mod 8), and 8 | y ⇒ F ≡ 1 (mod 8)   (Φ_n(y) ≡ 1 − μ(n)y mod y²).

    m8_div      8a + 1 = (8b + s)·F, s ∈ {1, 5} ⇒ F ≡ s (mod 8)      (5·5 ≡ 1)
    base8, sqfree8
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import lang.PhiSq4

namespace PhiSq

open FTAChain TwoPrime PhiInv

theorem m8_div (a b s F : Nat) (hs : s = 1 ∨ s = 5) (h : 8 * a + 1 = (8 * b + s) * F) : ∃ c, F = 8 * c + s := by
  obtain ⟨q, ρ, hq, hρ⟩ := Order.divmod 7 F
  have e : (8 * b + s) * F = (8 * b * q + b * ρ + s * q) * (7 + 1) + s * ρ := by rw [hq]; lib_nat
  rw [e] at h
  have h' : a * (7 + 1) + 1 = (8 * b * q + b * ρ + s * q) * (7 + 1) + s * ρ := by rw [← h]; lib_nat
  have lt8 : ∀ r, r + 1 ≤ 7 → r < 7 + 1 := fun r hr => Nat.lt_succ_of_le (Nat.le_trans (Nat.le_succ r) hr)
  have u1 : 1 < 7 + 1 := lt8 1 (Nat.le_add_left 2 5)
  -- s·ρ = 8·w + t with t the residue
  have key : ∀ w t, t < 7 + 1 → s * ρ = w * (7 + 1) + t → t = 1 := fun w t ht hst =>
    (Inf3mod8.uniq_rem 7 a (8 * b * q + b * ρ + s * q + w) 1 t u1 ht (h'.trans (by rw [hst]; lib_nat))).symm
  rcases hs with hs | hs <;> subst hs
  · match ρ, hρ with
    | 0, _ => exact absurd (key 0 0 (Nat.zero_lt_succ 7) (by lib_nat)) (fun e => Nat.noConfusion e)
    | 1, _ => exact ⟨q, by rw [hq]; lib_nat⟩
    | ρ + 2, hρ =>
      exact absurd (key 0 (ρ + 2) hρ (by lib_nat)) (fun e => Nat.noConfusion (Nat.succ.inj e))
  · match ρ, hρ with
    | 0, _ => exact absurd (key 0 0 (Nat.zero_lt_succ 7) (by lib_nat)) (fun e => Nat.noConfusion e)
    | 1, _ => exact absurd (key 0 5 (lt8 5 (Nat.le_add_left 6 1)) (by lib_nat)) (fun e => Nat.noConfusion (Nat.succ.inj e))
    | 2, _ => exact absurd (key 1 2 (lt8 2 (Nat.le_add_left 3 4)) (by lib_nat)) (fun e => Nat.noConfusion (Nat.succ.inj e))
    | 3, _ => exact absurd (key 1 7 (Nat.lt_succ_self 7) (by lib_nat)) (fun e => Nat.noConfusion (Nat.succ.inj e))
    | 4, _ => exact absurd (key 2 4 (lt8 4 (Nat.le_add_left 5 2)) (by lib_nat)) (fun e => Nat.noConfusion (Nat.succ.inj e))
    | 5, _ => exact ⟨q, by rw [hq]; lib_nat⟩
    | 6, _ => exact absurd (key 3 6 (lt8 6 (Nat.le_refl 7)) (by lib_nat)) (fun e => Nat.noConfusion (Nat.succ.inj e))
    | 7, _ => exact absurd (key 4 3 (lt8 3 (Nat.le_add_left 4 3)) (by lib_nat)) (fun e => Nat.noConfusion (Nat.succ.inj e))
    | ρ + 8, hρ => exact absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_self 7) (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_left 8 ρ)) hρ))) (Nat.lt_irrefl 7)

def R8 (y F : Nat) : Prop := (∀ k, y = 8 * k + 4 → ∃ a, F = 8 * a + 5) ∧ (∀ k, y = 8 * k → ∃ a, F = 8 * a + 1)

theorem base8 (y j : Nat) : R8 y (gN y (j + 1 + 1)) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · rw [show j + 1 + 1 = 1 + (1 + j) by lib_nat, gN_one, gN_one, hk]
    generalize gN (8 * k + 4) j = X
    exact ⟨k + (8 * k * k + 8 * k + 2) * X, by lib_nat⟩
  · rw [show j + 1 + 1 = 1 + (j + 1) by lib_nat, gN_one, hk]
    exact ⟨k * gN (8 * k) (j + 1), by lib_nat⟩

theorem sqfree8 (j : Nat) (L : List Nat) : Good (j :: L) → ∀ y', AllDv (j :: L) (y' + 1 + 1) →
    ∃ F, Inv (pr (j :: L)) (y' + 1 + 1) F ∧ (y' + 1 + 1) ^ ph j L ≤ cs L * F ∧ F ≤ cs L * (y' + 1 + 1) ^ ph j L ∧
      R8 (y' + 1 + 1) F := by
  induction L generalizing j with
  | nil =>
    intro hG y' hA
    have hb := PhiSize.gN_bounds y' (j + 1)
    refine ⟨gN (y' + 1 + 1) (j + 1 + 1), ?_, Nat.le_trans hb.1 ?_, hb.2, base8 _ j⟩
    · show Inv (1 * (j + 1 + 1)) _ _
      rw [Nat.one_mul]; exact inv_base j _ hG.1 hA.1
    · show _ ≤ 2 * _
      exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq (Nat.two_mul _).symm)
  | cons k L ih =>
    intro hG y' hA
    obtain ⟨hq, hqn, hG'⟩ := hG
    have hy2 : 2 ≤ (y' + 1 + 1) ^ (j + 1 + 1) :=
      Nat.le_trans (Nat.le_add_left 2 y') (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
        (Nat.le_trans (Nat.mul_le_mul_left (y' + 1 + 1) (Cheb.pow_pos' _ (Nat.le_add_left 1 (y' + 1)) (j + 1)))
          (Nat.le_of_eq (Nat.mul_comm _ _))))
    obtain ⟨y'', hy''⟩ := Cheb.le_dest2 2 _ hy2
    have hA1 : AllDv (k :: L) (y'' + 1 + 1) := by
      rw [show y'' + 1 + 1 = y'' + 2 from rfl, hy'']; exact allDv_pow (j + 1) _ _ hA.2
    obtain ⟨F0, I0, l0, u0, r0⟩ := ih k hG' y' hA.2
    obtain ⟨F1, I1, l1, u1, r1⟩ := ih k hG' y'' hA1
    rw [show y'' + 1 + 1 = (y' + 1 + 1) ^ (j + 1 + 1) from hy''] at I1 l1 u1 r1
    rw [pow_mul', Nat.mul_comm (j + 1 + 1) (ph k L),
      show ph k L * (j + 1 + 1) = ph k L + ph k L * (j + 1) by lib_nat, pow_add'] at l1 u1
    have hY : 1 ≤ (y' + 1 + 1) ^ ph k L := Cheb.pow_pos' _ (Nat.le_add_left 1 (y' + 1)) _
    have hF0 : 1 ≤ F0 := by
      match F0, l0 with
      | 0, l0 => exact absurd (Nat.le_trans hY (Nat.le_trans l0 (Nat.le_of_eq (Nat.mul_zero _)))) (Nat.not_succ_le_zero 0)
      | f + 1, _ => exact Nat.le_add_left 1 f
    have hn := pr_pos (k :: L)
    have hD := step_dv j (pr (k :: L)) (y' + 1 + 1) F0 F1 hq hA.1 hqn hn hF0 I0 I1
    obtain ⟨F, hF⟩ := hD
    have hF' : F1 = F0 * F := hF.trans (Nat.mul_comm _ _)
    have hsz := PhiSize.size_step (cs L) _ _ F0 F1 F hY l1 u1 l0 u0 hF'
    -- residues
    have hR : R8 (y' + 1 + 1) F := by
      refine ⟨fun kk hk => ?_, fun kk hk => ?_⟩
      · obtain ⟨b, hb⟩ := r0.1 kk hk
        obtain ⟨a, ha⟩ := r1.2 ((y' + 1 + 1) ^ j * (8 * kk * kk + 8 * kk + 2)) (by
          show (y' + 1 + 1) ^ j * (y' + 1 + 1) * (y' + 1 + 1) = _
          rw [hk]; generalize (8 * kk + 4) ^ j = P; lib_nat)
        exact m8_div a b 5 F (Or.inr rfl) (by rw [← ha, hF', hb])
      · obtain ⟨b, hb⟩ := r0.2 kk hk
        obtain ⟨a, ha⟩ := r1.2 (kk * (y' + 1 + 1) ^ (j + 1)) (by
          show (y' + 1 + 1) ^ (j + 1) * (y' + 1 + 1) = _
          rw [hk]; generalize (8 * kk) ^ (j + 1) = P; lib_nat)
        exact m8_div a b 1 F (Or.inl rfl) (by rw [← ha, hF', hb])
    refine ⟨F, ?_, hsz.1, hsz.2, hR⟩
    have hn2 : 2 ≤ pr (k :: L) := Nat.le_trans (Nat.le_add_left 2 k) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
      (Nat.mul_le_mul_right (k + 1 + 1) (pr_pos L)))
    obtain ⟨n', hn'⟩ := Cheb.le_dest2 2 _ hn2
    rw [← hn'] at I0 I1
    show Inv (pr (k :: L) * (j + 1 + 1)) _ F
    rw [← hn']
    exact step_inv j n' (y' + 1 + 1) F0 F1 F hq hA.1 hF0 I0 I1 hF'

end PhiSq

#print axioms PhiSq.m8_div
#print axioms PhiSq.base8
#print axioms PhiSq.sqfree8
