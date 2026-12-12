/-
  lang/Orbit4 — T43, cycle 376: counting orbits of an order-4 map by sums (G5 order 4, counting tool).

    m4, m4_mem, m4_le, m4_rot, one_min4
    orbit4   τ⁴ = id, H∘τ = H, H = 0 wherever τ²x = x ⟹ Σ H = 4·Σ H·[x least in its orbit]
             (if τ²x ≠ x the four points x, τx, τ²x, τ³x are distinct: τ³x = x would give τx = τ⁴x... = x)
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.Orbit5

namespace Orbit4

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum Orbit5
open FiniteRecChain (ite_pos' ite_neg')

def m4 (a b c d : Nat) : Nat := mn a (mn b (mn c d))

theorem m4_mem (a b c d : Nat) : m4 a b c d = a ∨ m4 a b c d = b ∨ m4 a b c d = c ∨ m4 a b c d = d := by
  unfold m4
  rcases mn_or a (mn b (mn c d)) with h | h
  · exact Or.inl h
  rw [h]
  rcases mn_or b (mn c d) with h | h
  · exact Or.inr (Or.inl h)
  rw [h]
  rcases mn_or c d with h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem m4_le (a b c d : Nat) : m4 a b c d ≤ a ∧ m4 a b c d ≤ b ∧ m4 a b c d ≤ c ∧ m4 a b c d ≤ d := by
  unfold m4
  exact ⟨mn_le_l _ _, Nat.le_trans (mn_le_r _ _) (mn_le_l _ _), Nat.le_trans (mn_le_r _ _) (Nat.le_trans (mn_le_r _ _) (mn_le_l _ _)),
    Nat.le_trans (mn_le_r _ _) (Nat.le_trans (mn_le_r _ _) (mn_le_r _ _))⟩

theorem m4_rot (a b c d : Nat) : m4 b c d a = m4 a b c d := by
  have l1 := m4_le a b c d
  have l2 := m4_le b c d a
  apply Nat.le_antisymm
  · rcases m4_mem a b c d with h | h | h | h <;> rw [h]
    · exact l2.2.2.2
    · exact l2.1
    · exact l2.2.1
    · exact l2.2.2.1
  · rcases m4_mem b c d a with h | h | h | h <;> rw [h]
    · exact l1.2.1
    · exact l1.2.2.1
    · exact l1.2.2.2
    · exact l1.1

theorem one_min4 (a b c d : Nat) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    eqI a (m4 a b c d) + eqI b (m4 a b c d) + eqI c (m4 a b c d) + eqI d (m4 a b c d) = 1 := by
  unfold eqI
  rcases m4_mem a b c d with h | h | h | h <;> rw [h]
  · rw [ite_pos' _ _ rfl, ite_neg' _ _ (fun e => hab e.symm), ite_neg' _ _ (fun e => hac e.symm), ite_neg' _ _ (fun e => had e.symm)]; rfl
  · rw [ite_neg' _ _ hab, ite_pos' _ _ rfl, ite_neg' _ _ (fun e => hbc e.symm), ite_neg' _ _ (fun e => hbd e.symm)]; rfl
  · rw [ite_neg' _ _ hac, ite_neg' _ _ hbc, ite_pos' _ _ rfl, ite_neg' _ _ (fun e => hcd e.symm)]; rfl
  · rw [ite_neg' _ _ had, ite_neg' _ _ hbd, ite_neg' _ _ hcd, ite_pos' _ _ rfl]; rfl

section General
variable {G : Type} [DecidableEq G]

/-- **Orbits of an order-4 map** with H = 0 on the points fixed by τ². -/
theorem orbit4 (els : List G) (hc : Complete LibInt.intR els) (code : G → Nat) (hinj : ∀ u v, code u = code v → u = v)
    (sg : G → G) (h4 : ∀ x, sg (sg (sg (sg x))) = x) (H : G → Int) (hH : ∀ x, H (sg x) = H x) (hfix : ∀ x, sg (sg x) = x → H x = 0) :
    sumK LibInt.intR H els = 4 * sumK LibInt.intR (fun x => H x * eqI (code x) (m4 (code x) (code (sg x)) (code (sg (sg x))) (code (sg (sg (sg x)))))) els := by
  let Ls : G → Int := fun x => eqI (code x) (m4 (code x) (code (sg x)) (code (sg (sg x))) (code (sg (sg (sg x)))))
  have hpt : ∀ x, H x = H x * Ls x + H x * Ls (sg x) + H x * Ls (sg (sg x)) + H x * Ls (sg (sg (sg x))) := fun x => by
    by_cases hx : sg (sg x) = x
    · rw [hfix x hx]; lib_int
    · have ne : ∀ u v : G, u ≠ v → code u ≠ code v := fun u v h e => h (hinj u v e)
      have shift : ∀ y z : G, y ≠ z → sg y ≠ sg z := fun y z h e => h (by
        calc y = sg (sg (sg (sg y))) := (h4 y).symm
          _ = sg (sg (sg (sg z))) := by rw [e]
          _ = z := h4 z)
      have d01 : sg x ≠ x := fun e => hx (by rw [e, e])
      have d02 : sg (sg x) ≠ x := hx
      have d03 : sg (sg (sg x)) ≠ x := fun e => d01 (by
        calc sg x = sg (sg (sg (sg x))) := by rw [e]
          _ = x := h4 x)
      have d12 := shift _ _ d01
      have d13 := shift _ _ d02
      have d23 := shift _ _ d12
      have hm := one_min4 (code x) (code (sg x)) (code (sg (sg x))) (code (sg (sg (sg x))))
        (ne _ _ (fun e => d01 e.symm)) (ne _ _ (fun e => d02 e.symm)) (ne _ _ (fun e => d03 e.symm))
        (ne _ _ (fun e => d12 e.symm)) (ne _ _ (fun e => d13 e.symm)) (ne _ _ (fun e => d23 e.symm))
      have r1 : Ls (sg x) = eqI (code (sg x)) (m4 (code x) (code (sg x)) (code (sg (sg x))) (code (sg (sg (sg x))))) := by
        show eqI _ (m4 _ _ _ (code (sg (sg (sg (sg x)))))) = _; rw [h4, m4_rot]
      have r2 : Ls (sg (sg x)) = eqI (code (sg (sg x))) (m4 (code x) (code (sg x)) (code (sg (sg x))) (code (sg (sg (sg x))))) := by
        show eqI _ (m4 _ _ (code (sg (sg (sg (sg x))))) (code (sg (sg (sg (sg (sg x))))))) = _; rw [h4, m4_rot, m4_rot]
      have r3 : Ls (sg (sg (sg x))) = eqI (code (sg (sg (sg x)))) (m4 (code x) (code (sg x)) (code (sg (sg x))) (code (sg (sg (sg x))))) := by
        show eqI _ (m4 _ (code (sg (sg (sg (sg x))))) (code (sg (sg (sg (sg (sg x)))))) (code (sg (sg (sg (sg (sg (sg x)))))))) = _
        rw [h4, m4_rot, m4_rot, m4_rot]
      rw [r1, r2, r3]
      show H x = H x * eqI (code x) _ + _ + _ + _
      generalize m4 (code x) (code (sg x)) (code (sg (sg x))) (code (sg (sg (sg x)))) = μ at hm ⊢
      generalize eqI (code x) μ = u0 at hm ⊢; generalize eqI (code (sg x)) μ = u1 at hm ⊢
      generalize eqI (code (sg (sg x))) μ = u2 at hm ⊢; generalize eqI (code (sg (sg (sg x)))) μ = u3 at hm ⊢
      calc H x = H x * (u0 + u1 + u2 + u3) := by rw [hm]; lib_int
        _ = _ := by lib_int
  have q1 : sumK LibInt.intR (fun x => H x * Ls (sg x)) els = sumK LibInt.intR (fun x => H x * Ls x) els := by
    refine Eq.trans ?_ (FiniteRecChain.reindex LibInt.intR els hc sg (fun x => sg (sg (sg x))) (fun x => h4 x) (fun y => h4 y) (fun y => H y * Ls y))
    exact sumK_ext LibInt.intR _ _ (fun x => by show H x * Ls (sg x) = H (sg x) * Ls (sg x); rw [hH]) _
  have q2 : sumK LibInt.intR (fun x => H x * Ls (sg (sg x))) els = sumK LibInt.intR (fun x => H x * Ls x) els := by
    refine Eq.trans ?_ (FiniteRecChain.reindex LibInt.intR els hc (fun x => sg (sg x)) (fun x => sg (sg x)) (fun x => h4 x) (fun y => h4 y) (fun y => H y * Ls y))
    exact sumK_ext LibInt.intR _ _ (fun x => by show H x * Ls (sg (sg x)) = H (sg (sg x)) * Ls (sg (sg x)); rw [hH, hH]) _
  have q3 : sumK LibInt.intR (fun x => H x * Ls (sg (sg (sg x)))) els = sumK LibInt.intR (fun x => H x * Ls x) els := by
    refine Eq.trans ?_ (FiniteRecChain.reindex LibInt.intR els hc (fun x => sg (sg (sg x))) sg (fun x => h4 x) (fun y => h4 y) (fun y => H y * Ls y))
    exact sumK_ext LibInt.intR _ _ (fun x => by show H x * Ls (sg (sg (sg x))) = H (sg (sg (sg x))) * Ls (sg (sg (sg x))); rw [hH, hH, hH]) _
  rw [sumK_ext LibInt.intR _ _ hpt, QuadDiagonal.sI_add, QuadDiagonal.sI_add, QuadDiagonal.sI_add, q1, q2, q3]
  generalize sumK LibInt.intR (fun x => H x * Ls x) els = T
  lib_int

end General

end Orbit4

#print axioms Orbit4.m4_mem
#print axioms Orbit4.m4_le
#print axioms Orbit4.m4_rot
#print axioms Orbit4.one_min4
#print axioms Orbit4.orbit4
