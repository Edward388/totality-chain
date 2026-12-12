/-
  lib/SL2ZHermite.lean — T46 shared library: Hermite normal form of 2 × 2 integer matrices under SL_2(ℤ) on the left
  (Gen of lib/SL2Z). The Euclid descent of lib/SL2Z on |a| + |c| needs no determinant condition.
    herm_col      ∀ M, ∃ γ ∈ Gen, (γ M).c = 0
    herm_det      ∃ γ ∈ Gen, γ M = [[a', b', 0, d']] with a' d' = det M
    herm_pos      ∃ γ ∈ Gen, γ M = [[A, b', 0, d']] with A a natural number and A d' = det M
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SL2ZInv

namespace LibSL2ZHermite
open DetChain LibRing LibHamSplit LibHamSL2 LibSL2Elem LibSL2Z LibSL2ZInv

def Tri (M : M2 Int) : Prop := ∃ γ : M2 Int, Gen γ ∧ (mmul Z γ M).m10 = Z.zero

theorem tri_zero (M : M2 Int) (h : M.m10 = Z.zero) : Tri M :=
  ⟨id2 Z, Gen.one, by rw [id_mul]; exact h⟩

theorem tri_pull (P M : M2 Int) (hP : Gen P) (h : Tri (mmul Z P M)) : Tri M :=
  match h with
  | ⟨γ, hγ, e⟩ => ⟨mmul Z γ P, Gen.mul hγ hP, by rw [mmul_assoc]; exact e⟩

theorem t_step_h (n : Nat) (IH : ∀ M : M2 Int, M.m00.natAbs + M.m10.natAbs ≤ n → Tri M)
    (M : M2 Int) (hle : M.m10.natAbs ≤ M.m00.natAbs) (hC : 1 ≤ M.m10.natAbs)
    (hn : M.m00.natAbs + M.m10.natAbs ≤ n + 1) : Tri M := by
  match red_step M.m00 M.m10 hle with
  | ⟨k, _, hk⟩ =>
    have h1 := (t_entries k M).1
    have h2 := (t_entries k M).2
    exact tri_pull _ M (gen_e12 k) (IH _ (by
        rw [h1, h2, hk]
        exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left hC _) hn)))

theorem herm_main : ∀ n : Nat, ∀ M : M2 Int, M.m00.natAbs + M.m10.natAbs ≤ n → Tri M
  | 0, M, h => tri_zero M (zero_of_natAbs _ (Nat.le_antisymm (Nat.le_trans (Nat.le_add_left _ _) h) (Nat.zero_le _)))
  | n + 1, M, h => by
    match decEq M.m10 Z.zero with
    | isTrue hc => exact tri_zero M hc
    | isFalse hc =>
      have hC : 1 ≤ M.m10.natAbs := by
        cases hz : M.m10.natAbs with
        | zero => exact absurd (zero_of_natAbs _ hz) hc
        | succ m => exact Nat.succ_le_succ (Nat.zero_le m)
      cases Nat.lt_or_ge M.m00.natAbs M.m10.natAbs with
      | inr hge => exact t_step_h n (herm_main n) M hge hC h
      | inl hlt =>
        have e1 := (s_entries M).1
        have e2 := (s_entries M).2
        apply tri_pull sS M Gen.s
        match decEq M.m00 Z.zero with
        | isTrue ha => exact tri_zero _ (by rw [e2, ha])
        | isFalse ha =>
          have hA : 1 ≤ M.m00.natAbs := by
            cases hz : M.m00.natAbs with
            | zero => exact absurd (zero_of_natAbs _ hz) ha
            | succ m => exact Nat.succ_le_succ (Nat.zero_le m)
          have habs : (mmul Z sS M).m00.natAbs = M.m10.natAbs := by
            rw [e1]; show (-M.m10).natAbs = _; exact Int.natAbs_neg _
          exact t_step_h n (herm_main n) _ (by rw [habs, e2]; exact Nat.le_of_lt hlt) (by rw [e2]; exact hA)
            (by rw [habs, e2, Nat.add_comm]; exact h)

/-- **Hermite column**: every integer matrix is made upper triangular by SL_2(ℤ) on the left. -/
theorem herm_col (M : M2 Int) : Tri M := herm_main _ M (Nat.le_refl _)

theorem upper_eta : ∀ P : M2 Int, P.m10 = Z.zero → P = ⟨P.m00, P.m01, Z.zero, P.m11⟩
  | ⟨_, _, _, _⟩, h => by rw [← h]

/-- Upper triangular form with the determinant preserved. -/
theorem herm_det (M : M2 Int) : ∃ γ : M2 Int, Gen γ ∧ ∃ a b d : Int,
    mmul Z γ M = ⟨a, b, Z.zero, d⟩ ∧ Z.mul a d = det2 Z M :=
  match herm_col M with
  | ⟨γ, hγ, e⟩ => ⟨γ, hγ, (mmul Z γ M).m00, (mmul Z γ M).m01, (mmul Z γ M).m11, upper_eta _ e, by
      have hd : det2 Z (mmul Z γ M) = det2 Z M := by rw [det_mul, gen_det hγ]; lib_ring
      rw [← hd]; show _ = Z.add (Z.mul _ _) (Z.neg (Z.mul _ (mmul Z γ M).m10)); rw [e]; lib_ring⟩

/-- **Positive leading entry**: after −I if needed, the top-left entry is a natural number. -/
theorem herm_pos (M : M2 Int) : ∃ γ : M2 Int, Gen γ ∧ ∃ (A : Nat) (b d : Int),
    mmul Z γ M = ⟨(A : Int), b, Z.zero, d⟩ ∧ Z.mul (A : Int) d = det2 Z M :=
  match herm_det M with
  | ⟨γ, hγ, a, b, d, e, hd⟩ => by
    cases Int.natAbs_eq a with
    | inl ha => exact ⟨γ, hγ, a.natAbs, b, d, by rw [e, ← ha], by rw [← ha]; exact hd⟩
    | inr ha =>
      generalize a.natAbs = A at ha
      have ha' : a = Z.neg (A : Int) := ha
      subst ha'
      refine ⟨mmul Z negI γ, Gen.mul gen_negI hγ, A, Z.neg b, Z.neg d, ?_, ?_⟩
      · rw [mmul_assoc, e]
        apply m2_ext
        · show Z.add (Z.mul (Z.neg Z.one) (Z.neg (A : Int))) (Z.mul Z.zero Z.zero) = (A : Int)
          lib_ring
        · show Z.add (Z.mul (Z.neg Z.one) b) (Z.mul Z.zero d) = Z.neg b
          lib_ring
        · show Z.add (Z.mul Z.zero (Z.neg (A : Int))) (Z.mul (Z.neg Z.one) Z.zero) = Z.zero
          lib_ring
        · show Z.add (Z.mul Z.zero b) (Z.mul (Z.neg Z.one) d) = Z.neg d
          lib_ring
      · rw [← hd]
        lib_ring

end LibSL2ZHermite

#print axioms LibSL2ZHermite.tri_zero
#print axioms LibSL2ZHermite.tri_pull
#print axioms LibSL2ZHermite.t_step_h
#print axioms LibSL2ZHermite.herm_main
#print axioms LibSL2ZHermite.herm_col
#print axioms LibSL2ZHermite.upper_eta
#print axioms LibSL2ZHermite.herm_det
#print axioms LibSL2ZHermite.herm_pos
