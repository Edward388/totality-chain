/-
  lib/CompanionMin.lean — T46 shared library, cycle 433 (G100): minimality of the companion matrix.

  C = LibCompanion.comp c n, q of degree ≤ n (coefficients q_0, …, q_n):
    min_vec     (Σ_{k≤n} q_k C^k e₀)_i = 0 (i ≤ n) ⇒ q = 0            (C^k e₀ = e_k)
    min_mat     Σ_{k≤n} q_k C^k = 0 (matrix, i, j ≤ n) ⇒ q = 0           (min_vec on column 0)
  (So p(C) = 0 of degree n+1 (CompanionCH3) is minimal — the minimal polynomial of the companion matrix = the characteristic polynomial.)
  Lean 4 core only, no axioms.
-/
import lib.Interp2

namespace LibCompanionMin
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCompanion LibCompanionCH LibCompanionCH2

variable {R : Type} (K : CRing R) (c : Nat → R) (n : Nat)

theorem min_vec (q : Nat → R)
    (h : ∀ i, i < n + 1 → sum (toSemi K) (fun k => K.mul (q k) (itv K c n (ev K 0) k i)) (rng (n + 1)) = K.zero)
    (i : Nat) (hi : i < n + 1) : q i = K.zero := by
  have e := h i hi
  rw [sum_ext_mem (toSemi K) _ (fun k => K.mul (indK (toSemi K) (decide (k = i))) (q k)) (rng (n + 1)) (fun k hk => by
    rw [← it_itv, it_e K c n k (Nat.le_of_lt_succ (LibBinom.mem_rng hk)) i]
    show K.mul (q k) (indK (toSemi K) (decide (i = k))) = _
    rw [LibGS.decide_congr (p := i = k) (q := k = i) Eq.symm Eq.symm]; exact K.mul_comm _ _),
    LibDetKernel.pick_rng K (n + 1) i hi] at e
  exact e

/-- **Σ_{k≤n} q_k C^k = 0 ⇒ q = 0.** -/
theorem min_mat (q : Nat → R)
    (h : ∀ i j, i < n + 1 → j < n + 1 →
      sum (toSemi K) (fun k => K.mul (q k) (mpow (toSemi K) (n + 1) (comp K c n) k i j)) (rng (n + 1)) = K.zero)
    (i : Nat) (hi : i < n + 1) : q i = K.zero :=
  min_vec K c n q (fun i hi => by
    rw [← h i 0 hi (Nat.zero_lt_succ n)]
    exact sum_ext (toSemi K) _ _ (fun k => by
      rw [LibPowTrace.mpow_itv K c n k i 0 hi (Nat.zero_lt_succ n)]) _) i hi

end LibCompanionMin

#print axioms LibCompanionMin.min_vec
#print axioms LibCompanionMin.min_mat
