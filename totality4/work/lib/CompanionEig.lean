/-
  lib/CompanionEig.lean — T46 shared library, cycle 373 (G48): eigenvectors of the companion matrix.

  p(x) = x^{n+1} + Σ_{i ≤ n} c_i x^i, C = LibCompanion.comp c n, v = (1, r, …, r^n):
    eig_T     p(r) = 0 ⇒ (Cᵀ v)_j = Σ_i C_{ij} r^i = r · r^j   (j ≤ n)
  (j < n: column j has only C_{j+1,j} = 1; j = n: −Σ c_i r^i = r^{n+1}.)
  Lean 4 core only, no axioms.
-/
import lib.CompanionChar

namespace LibCompanionEig
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCompanion

variable {R : Type} (K : CRing R)

/-- **p(r) = 0 ⇒ Cᵀ (r^i)_i = r (r^i)_i.** -/
theorem eig_T (c : Nat → R) (n : Nat) (r : R)
    (hp : K.add (pw K r (n + 1)) (sum (toSemi K) (fun i => K.mul (c i) (pw K r i)) (rng (n + 1))) = K.zero)
    (j : Nat) (hj : j < n + 1) :
    sum (toSemi K) (fun i => K.mul (comp K c n i j) (pw K r i)) (rng (n + 1)) = K.mul r (pw K r j) := by
  cases Nat.decEq j n with
  | isTrue e =>
    subst e
    rw [sum_ext (toSemi K) _ (fun i => K.neg (K.mul (c i) (pw K r i))) (fun i => by
      show K.mul (cond (Nat.beq j j) (K.neg (c i)) _) (pw K r i) = _
      rw [LibMod.beq_self]; show K.mul (K.neg (c i)) (pw K r i) = _; lib_ring)]
    rw [sum_neg]
    generalize hS : sum (toSemi K) (fun i => K.mul (c i) (pw K r i)) (rng (j + 1)) = S at hp
    show K.neg S = K.mul r (pw K r j)
    have : K.neg S = K.add (K.neg S) (K.add (pw K r (j + 1)) S) := by rw [hp]; lib_ring
    rw [this]; show K.add (K.neg S) (K.add (K.mul (pw K r j) r) S) = _; lib_ring
  | isFalse e =>
    have hj1 : j + 1 < n + 1 := Nat.succ_lt_succ (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) e)
    rw [sum_ext (toSemi K) _ (fun i => K.mul (indK (toSemi K) (decide (i = j + 1))) (pw K r i)) (fun i => by
      show K.mul (cond (Nat.beq j n) _ (cond (Nat.beq i (j + 1)) K.one K.zero)) (pw K r i) = _
      rw [LibDetAlt.beq_ne e]
      cases Nat.decEq i (j + 1) with
      | isTrue e2 => rw [e2, LibMod.beq_self, decide_eq_true rfl]; rfl
      | isFalse e2 => rw [LibDetAlt.beq_ne e2, decide_eq_false e2]; rfl)]
    rw [LibDetKernel.pick_rng K (n + 1) (j + 1) hj1]
    show K.mul (pw K r j) r = _; lib_ring

end LibCompanionEig

#print axioms LibCompanionEig.eig_T
