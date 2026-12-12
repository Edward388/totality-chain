/-
  lang/OrbitV4 — T43, cycle 393: orbits of a Klein four group counted by sums (tool for 4 | #E with full 2-torsion).

    orbitV4   σ² = τ² = id, στ = τσ, H invariant under σ and τ, H = 0 wherever σx = x, τx = x or στx = x
              ⟹ Σ H = 4·Σ H·[x least in its orbit {x, σx, τx, στx}]
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.Orbit4

namespace OrbitV4

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum Orbit5 Orbit4
open FiniteRecChain (ite_pos' ite_neg')

section General
variable {G : Type} [DecidableEq G]

theorem orbitV4 (els : List G) (hc : Complete LibInt.intR els) (code : G → Nat) (hinj : ∀ u v, code u = code v → u = v)
    (s t : G → G) (hs : ∀ x, s (s x) = x) (ht : ∀ x, t (t x) = x) (hst : ∀ x, s (t x) = t (s x))
    (H : G → Int) (hHs : ∀ x, H (s x) = H x) (hHt : ∀ x, H (t x) = H x)
    (hfix : ∀ x, (s x = x ∨ t x = x ∨ s (t x) = x) → H x = 0) :
    sumK LibInt.intR H els = 4 * sumK LibInt.intR (fun x => H x * eqI (code x) (m4 (code x) (code (s x)) (code (t x)) (code (s (t x))))) els := by
  let Ls : G → Int := fun x => eqI (code x) (m4 (code x) (code (s x)) (code (t x)) (code (s (t x))))
  -- the minimum over the orbit is the same from every point of the orbit
  have m4_perm1 : ∀ a b c d : Nat, m4 b a d c = m4 a b c d := fun a b c d => by
    have l1 := m4_le a b c d; have l2 := m4_le b a d c
    apply Nat.le_antisymm
    · rcases m4_mem a b c d with h | h | h | h <;> rw [h]
      · exact l2.2.1
      · exact l2.1
      · exact l2.2.2.2
      · exact l2.2.2.1
    · rcases m4_mem b a d c with h | h | h | h <;> rw [h]
      · exact l1.2.1
      · exact l1.1
      · exact l1.2.2.2
      · exact l1.2.2.1
  have m4_perm2 : ∀ a b c d : Nat, m4 c d a b = m4 a b c d := fun a b c d => by
    have l1 := m4_le a b c d; have l2 := m4_le c d a b
    apply Nat.le_antisymm
    · rcases m4_mem a b c d with h | h | h | h <;> rw [h]
      · exact l2.2.2.1
      · exact l2.2.2.2
      · exact l2.1
      · exact l2.2.1
    · rcases m4_mem c d a b with h | h | h | h <;> rw [h]
      · exact l1.2.2.1
      · exact l1.2.2.2
      · exact l1.1
      · exact l1.2.1
  have hpt : ∀ x, H x = H x * Ls x + H x * Ls (s x) + H x * Ls (t x) + H x * Ls (s (t x)) := fun x => by
    by_cases hx : (s x = x ∨ t x = x ∨ s (t x) = x)
    · rw [hfix x hx]; lib_int
    · have ne : ∀ u v : G, u ≠ v → code u ≠ code v := fun u v h e => h (hinj u v e)
      have n1 : s x ≠ x := fun e => hx (Or.inl e)
      have n2 : t x ≠ x := fun e => hx (Or.inr (Or.inl e))
      have n3 : s (t x) ≠ x := fun e => hx (Or.inr (Or.inr e))
      -- s x ≠ t x : else s (t x) = s (s x) = x
      have n12 : s x ≠ t x := fun e => n3 (by rw [← e, hs])
      -- s x ≠ s (t x): else x = t x
      have n13 : s x ≠ s (t x) := fun e => n2 (by
        calc t x = s (s (t x)) := (hs _).symm
          _ = s (s x) := by rw [← e]
          _ = x := hs x)
      -- t x ≠ s (t x): else s (t x) = t x ⇒ s x' = x' for x' = t x, then x = t (t x) ... gives s x = x
      have n23 : t x ≠ s (t x) := fun e => n1 (by
        calc s x = s (t (t x)) := by rw [ht]
          _ = t (s (t x)) := hst _
          _ = t (t x) := by rw [← e]
          _ = x := ht x)
      have hm := one_min4 (code x) (code (s x)) (code (t x)) (code (s (t x)))
        (ne _ _ (fun e => n1 e.symm)) (ne _ _ (fun e => n2 e.symm)) (ne _ _ (fun e => n3 e.symm))
        (ne _ _ n12) (ne _ _ n13) (ne _ _ n23)
      have r1 : Ls (s x) = eqI (code (s x)) (m4 (code x) (code (s x)) (code (t x)) (code (s (t x)))) := by
        show eqI _ (m4 (code (s x)) (code (s (s x))) (code (t (s x))) (code (s (t (s x))))) = _
        rw [hs, ← hst, hs]; exact congrArg _ (m4_perm1 _ _ _ _)
      have r2 : Ls (t x) = eqI (code (t x)) (m4 (code x) (code (s x)) (code (t x)) (code (s (t x)))) := by
        show eqI _ (m4 (code (t x)) (code (s (t x))) (code (t (t x))) (code (s (t (t x))))) = _
        rw [ht]; exact congrArg _ (m4_perm2 _ _ _ _)
      have r3 : Ls (s (t x)) = eqI (code (s (t x))) (m4 (code x) (code (s x)) (code (t x)) (code (s (t x)))) := by
        show eqI _ (m4 (code (s (t x))) (code (s (s (t x)))) (code (t (s (t x)))) (code (s (t (s (t x)))))) = _
        rw [hs, ← hst, hs, ht]
        exact congrArg _ ((m4_perm1 _ _ _ _).trans (m4_perm2 _ _ _ _))
      rw [r1, r2, r3]
      show H x = H x * eqI (code x) _ + _ + _ + _
      generalize m4 (code x) (code (s x)) (code (t x)) (code (s (t x))) = μ at hm ⊢
      generalize eqI (code x) μ = u0 at hm ⊢; generalize eqI (code (s x)) μ = u1 at hm ⊢
      generalize eqI (code (t x)) μ = u2 at hm ⊢; generalize eqI (code (s (t x))) μ = u3 at hm ⊢
      calc H x = H x * (u0 + u1 + u2 + u3) := by rw [hm]; lib_int
        _ = _ := by lib_int
  have q1 : sumK LibInt.intR (fun x => H x * Ls (s x)) els = sumK LibInt.intR (fun x => H x * Ls x) els := by
    refine Eq.trans ?_ (FiniteRecChain.reindex LibInt.intR els hc s s (fun x => hs x) (fun y => hs y) (fun y => H y * Ls y))
    exact sumK_ext LibInt.intR _ _ (fun x => by show H x * Ls (s x) = H (s x) * Ls (s x); rw [hHs]) _
  have q2 : sumK LibInt.intR (fun x => H x * Ls (t x)) els = sumK LibInt.intR (fun x => H x * Ls x) els := by
    refine Eq.trans ?_ (FiniteRecChain.reindex LibInt.intR els hc t t (fun x => ht x) (fun y => ht y) (fun y => H y * Ls y))
    exact sumK_ext LibInt.intR _ _ (fun x => by show H x * Ls (t x) = H (t x) * Ls (t x); rw [hHt]) _
  have q3 : sumK LibInt.intR (fun x => H x * Ls (s (t x))) els = sumK LibInt.intR (fun x => H x * Ls x) els := by
    refine Eq.trans ?_ (FiniteRecChain.reindex LibInt.intR els hc (fun x => s (t x)) (fun x => s (t x))
      (fun x => by show s (t (s (t x))) = x; rw [hst x, ht, hs]) (fun y => by show s (t (s (t y))) = y; rw [hst y, ht, hs]) (fun y => H y * Ls y))
    exact sumK_ext LibInt.intR _ _ (fun x => by show H x * Ls (s (t x)) = H (s (t x)) * Ls (s (t x)); rw [hHs, hHt]) _
  rw [sumK_ext LibInt.intR _ _ hpt, QuadDiagonal.sI_add, QuadDiagonal.sI_add, QuadDiagonal.sI_add, q1, q2, q3]
  generalize sumK LibInt.intR (fun x => H x * Ls x) els = T
  lib_int

end General

end OrbitV4

#print axioms OrbitV4.orbitV4
