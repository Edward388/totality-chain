/-
  lang/PhiSq4 — T43, cycle 533: the squarefree induction of PhiSq with the residue of F mod 4:
  y ≡ 2 (mod 4) ⇒ F ≡ 3 (mod 4), and 4 | y ⇒ F ≡ 1 (mod 4)   (F = Φ_n(y) for squarefree n; Φ_n(y) ≡ 1 − μ(n)y mod y²).

    m4_div      4a + 1 = (4b + s)·F, s ∈ {1, 3} ⇒ F ≡ s (mod 4)
    base4       gN(y, q) ≡ 3 (y ≡ 2 mod 4), ≡ 1 (4 | y)
    sqfree4     PhiSq.sqfree plus the residues
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import lang.PhiSq
import lang.Inf3m4
import lang.Inf3mod8

namespace PhiSq

open FTAChain TwoPrime PhiInv

theorem lt4 (r : Nat) (h : r + 1 ≤ 3) : r < 3 + 1 := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_succ r) h)

theorem m4_div (a b s F : Nat) (hs : s = 1 ∨ s = 3) (h : 4 * a + 1 = (4 * b + s) * F) : ∃ c, F = 4 * c + s := by
  obtain ⟨q, ρ, hq, hρ⟩ := Order.divmod 3 F
  have e : (4 * b + s) * F = (4 * b * q + b * ρ + s * q) * (3 + 1) + s * ρ := by rw [hq]; lib_nat
  rw [e] at h
  have h' : a * (3 + 1) + 1 = (4 * b * q + b * ρ + s * q) * (3 + 1) + s * ρ := by rw [← h]; lib_nat
  have l1 : 1 < 3 + 1 := lt4 1 (Nat.le_add_left 2 1)
  have l0 : 0 < 3 + 1 := Nat.zero_lt_succ 3
  have l2 : 2 < 3 + 1 := lt4 2 (Nat.le_refl 3)
  have l3 : 3 < 3 + 1 := Nat.lt_succ_self 3
  match ρ, hρ, hs with
  | 0, _, Or.inl hs1 =>
    rw [hs1] at h'; exact absurd (Inf3mod8.uniq_rem 3 _ _ 1 0 l1 l0 h') (fun e => Nat.noConfusion e)
  | 0, _, Or.inr hs3 =>
    rw [hs3] at h'; exact absurd (Inf3mod8.uniq_rem 3 _ _ 1 0 l1 l0 h') (fun e => Nat.noConfusion e)
  | 1, _, Or.inl hs1 => exact ⟨q, by rw [hq, hs1]; lib_nat⟩
  | 1, _, Or.inr hs3 =>
    rw [hs3] at h'; exact absurd (Inf3mod8.uniq_rem 3 _ _ 1 3 l1 l3 h') (fun e => Nat.noConfusion (Nat.succ.inj e))
  | 2, _, Or.inl hs1 =>
    rw [hs1] at h'; exact absurd (Inf3mod8.uniq_rem 3 _ _ 1 2 l1 l2 h') (fun e => Nat.noConfusion (Nat.succ.inj e))
  | 2, _, Or.inr hs3 =>
    rw [hs3] at h'
    exact absurd (Inf3mod8.uniq_rem 3 a (4 * b * q + b * 2 + 3 * q + 1) 1 2 l1 l2 (h'.trans (by lib_nat))) (fun e => Nat.noConfusion (Nat.succ.inj e))
  | 3, _, Or.inl hs1 =>
    rw [hs1] at h'; exact absurd (Inf3mod8.uniq_rem 3 _ _ 1 3 l1 l3 h') (fun e => Nat.noConfusion (Nat.succ.inj e))
  | 3, _, Or.inr hs3 => exact ⟨q, by rw [hq, hs3]; lib_nat⟩
  | ρ + 4, hρ, _ => exact absurd (Nat.lt_of_lt_of_le l3 (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_left 4 ρ)) hρ))) (Nat.lt_irrefl 3)

def R4 (y F : Nat) : Prop := (∀ k, y = 4 * k + 2 → ∃ a, F = 4 * a + 3) ∧ (∀ k, y = 4 * k → ∃ a, F = 4 * a + 1)

theorem base4 (y j : Nat) : R4 y (gN y (j + 1 + 1)) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨a, ha⟩ := Cheb.g_mod4 k j
    exact ⟨a, by rw [hk, show 4 * k + 2 = 2 * (2 * k + 1) by lib_nat, ha]; lib_nat⟩
  · rw [show j + 1 + 1 = 1 + (j + 1) by lib_nat, gN_one, hk]
    exact ⟨k * gN (4 * k) (j + 1), by lib_nat⟩

theorem sqfree4 (j : Nat) (L : List Nat) : Good (j :: L) → ∀ y', AllDv (j :: L) (y' + 1 + 1) →
    ∃ F, Inv (pr (j :: L)) (y' + 1 + 1) F ∧ (y' + 1 + 1) ^ ph j L ≤ cs L * F ∧ F ≤ cs L * (y' + 1 + 1) ^ ph j L ∧
      R4 (y' + 1 + 1) F := by
  induction L generalizing j with
  | nil =>
    intro hG y' hA
    have hb := PhiSize.gN_bounds y' (j + 1)
    refine ⟨gN (y' + 1 + 1) (j + 1 + 1), ?_, Nat.le_trans hb.1 ?_, hb.2, base4 _ j⟩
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
    have hR : R4 (y' + 1 + 1) F := by
      refine ⟨fun kk hk => ?_, fun kk hk => ?_⟩
      · obtain ⟨b, hb⟩ := r0.1 kk hk
        obtain ⟨a, ha⟩ := r1.2 ((y' + 1 + 1) ^ j * (4 * kk * kk + 4 * kk + 1)) (by
          show (y' + 1 + 1) ^ j * (y' + 1 + 1) * (y' + 1 + 1) = _
          rw [hk]; generalize (4 * kk + 2) ^ j = P; lib_nat)
        exact m4_div a b 3 F (Or.inr rfl) (by rw [← ha, hF', hb])
      · obtain ⟨b, hb⟩ := r0.2 kk hk
        obtain ⟨a, ha⟩ := r1.2 (kk * (y' + 1 + 1) ^ (j + 1)) (by
          show (y' + 1 + 1) ^ (j + 1) * (y' + 1 + 1) = _
          rw [hk]; generalize (4 * kk) ^ (j + 1) = P; lib_nat)
        exact m4_div a b 1 F (Or.inl rfl) (by rw [← ha, hF', hb])
    refine ⟨F, ?_, hsz.1, hsz.2, hR⟩
    have hn2 : 2 ≤ pr (k :: L) := Nat.le_trans (Nat.le_add_left 2 k) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
      (Nat.mul_le_mul_right (k + 1 + 1) (pr_pos L)))
    obtain ⟨n', hn'⟩ := Cheb.le_dest2 2 _ hn2
    rw [← hn'] at I0 I1
    show Inv (pr (k :: L) * (j + 1 + 1)) _ F
    rw [← hn']
    exact step_inv j n' (y' + 1 + 1) F0 F1 F hq hA.1 hF0 I0 I1 hF'

end PhiSq

#print axioms PhiSq.lt4
#print axioms PhiSq.m4_div
#print axioms PhiSq.base4
#print axioms PhiSq.sqfree4
