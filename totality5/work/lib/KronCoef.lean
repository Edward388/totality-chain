/-
  lib/KronCoef.lean — T46 shared library, cycle 706 (G577): Rankin–Selberg coefficients c_k(A ⊗ B) = e_k (any n, m, k).

    lex           q < p ⇒ (q/m, q%m) is lexicographically smaller than (p/m, p%m) (own dm)
    kron_upper    A, B upper triangular ⇒ fl m (A ⊗ B) upper triangular (unbounded version; bounded version is LibKronTri.fl_tri)
    c_kron_tri    c_k(A ⊗ B) = e_k({A_ii B_jj})   (flattening of size n·m)
  Lean 4 core only, no axioms.
-/
import lib.TriCoefAll
import lib.KronDetGen

namespace LibKronCoef
open DetChain LibRing LibDivModOwn LibTriCoefAll

theorem lex (m' p q : Nat) (hq : q < p) :
    (dm (m' + 1) q).1 < (dm (m' + 1) p).1 ∨ ((dm (m' + 1) q).1 = (dm (m' + 1) p).1 ∧ (dm (m' + 1) q).2 < (dm (m' + 1) p).2) := by
  obtain ⟨hp1, hp2⟩ := dm_inv m' p
  obtain ⟨hq1, hq2⟩ := dm_inv m' q
  generalize (dm (m' + 1) p).1 = a at hp1 ⊢; generalize (dm (m' + 1) p).2 = b at hp1 hp2 ⊢
  generalize (dm (m' + 1) q).1 = c at hq1 ⊢; generalize (dm (m' + 1) q).2 = d at hq1 hq2 ⊢
  cases Nat.lt_or_ge c a with
  | inl h => exact Or.inl h
  | inr h =>
    cases Nat.decEq c a with
    | isTrue e =>
      subst e
      cases Nat.lt_or_ge d b with
      | inl h' => exact Or.inr ⟨rfl, h'⟩
      | inr h' =>
        exfalso
        apply Nat.not_lt_of_le _ hq
        rw [← hp1, ← hq1]; exact Nat.add_le_add_left h' _
    | isFalse e =>
      exfalso
      have hac : a + 1 ≤ c := Nat.lt_of_le_of_ne h (fun e' => e e'.symm)
      apply Nat.not_lt_of_le _ hq
      rw [← hp1, ← hq1]
      calc a * (m' + 1) + b ≤ a * (m' + 1) + (m' + 1) := Nat.add_le_add_left (Nat.le_of_lt hp2) _
        _ = (a + 1) * (m' + 1) := (Nat.succ_mul a (m' + 1)).symm
        _ ≤ c * (m' + 1) := Nat.mul_le_mul hac (Nat.le_refl _)
        _ ≤ c * (m' + 1) + d := Nat.le_add_right _ _

variable {R : Type} (K : CRing R)

theorem kron_upper (m' : Nat) (A B : Nat → Nat → R) (hA : ∀ s t, t < s → A s t = K.zero) (hB : ∀ s t, t < s → B s t = K.zero) :
    ∀ p q, q < p → LibKronDetGen.fl (m' + 1) (LibKron.kron K A B) p q = K.zero := by
  intro p q hq
  show K.mul (A (dm (m' + 1) p).1 (dm (m' + 1) q).1) (B (dm (m' + 1) p).2 (dm (m' + 1) q).2) = K.zero
  rcases lex m' p q hq with h | ⟨h1, h2⟩
  · rw [hA _ _ h]; generalize B (dm (m' + 1) p).2 (dm (m' + 1) q).2 = x; lib_ring
  · rw [hB _ _ h2]; generalize A (dm (m' + 1) p).1 (dm (m' + 1) q).1 = x; lib_ring

/-- **Rankin–Selberg coefficients (upper triangular, any n, m, k).** -/
theorem c_kron_tri (k n m' : Nat) (A B : Nat → Nat → R) (hA : ∀ s t, t < s → A s t = K.zero) (hB : ∀ s t, t < s → B s t = K.zero) :
    LibCharPolyC.c K k (n * (m' + 1)) (LibKronDetGen.fl (m' + 1) (LibKron.kron K A B))
      = esym K (n * (m' + 1)) k (fun p => K.mul (A (dm (m' + 1) p).1 (dm (m' + 1) p).1) (B (dm (m' + 1) p).2 (dm (m' + 1) p).2)) :=
  c_upper K k _ _ (kron_upper K m' A B hA hB)

end LibKronCoef

#print axioms LibKronCoef.lex
#print axioms LibKronCoef.kron_upper
#print axioms LibKronCoef.c_kron_tri
