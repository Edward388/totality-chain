/-
  lib/CompanionCH.lean — T46 shared library, cycle 379 (G54): cyclic vector of the companion matrix and Cayley–Hamilton.

  C = LibCompanion.comp c n ((n+1)×(n+1)), e_k = unit vector, it k = C^k e₀ (iterated mvec):
    mul_e        (C e_k)_i = C_ik
    it_e         k ≤ n ⇒ C^k e₀ = e_k
    it_top       C^{n+1} e₀ = −c
    ch_e0        i ≤ n ⇒ (C^{n+1} e₀ + Σ_{k ≤ n} c_k C^k e₀)_i = 0     (p(C) e₀ = 0)
  Lean 4 core only, no axioms.
-/
import lib.ChiShift
import lib.CompanionEig

namespace LibCompanionCH
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCompanion

variable {R : Type} (K : CRing R)

def ev (k : Nat) : Nat → R := fun i => indK (toSemi K) (decide (i = k))

/-- C^k e₀. -/
def it (c : Nat → R) (n : Nat) : Nat → Nat → R
  | 0 => ev K 0
  | k + 1 => mvec (toSemi K) (n + 1) (comp K c n) (it c n k)

theorem mul_e (c : Nat → R) (n k : Nat) (hk : k < n + 1) (i : Nat) :
    mvec (toSemi K) (n + 1) (comp K c n) (ev K k) i = comp K c n i k := by
  show sum (toSemi K) (fun j => K.mul (comp K c n i j) (indK (toSemi K) (decide (j = k)))) (rng (n + 1)) = _
  rw [sum_ext (toSemi K) _ (fun j => K.mul (indK (toSemi K) (decide (j = k))) (comp K c n i j))
    (fun j => K.mul_comm _ _)]
  exact LibDetKernel.pick_rng K (n + 1) k hk _

theorem it_e (c : Nat → R) (n : Nat) : ∀ k, k ≤ n → ∀ i, it K c n k i = ev K k i
  | 0, _, _ => rfl
  | k + 1, hk, i => by
    show mvec (toSemi K) (n + 1) (comp K c n) (it K c n k) i = _
    have e : mvec (toSemi K) (n + 1) (comp K c n) (it K c n k) i = mvec (toSemi K) (n + 1) (comp K c n) (ev K k) i :=
      sum_ext (toSemi K) _ _ (fun j => by rw [it_e c n k (Nat.le_of_succ_le hk) j]) _
    rw [e, mul_e K c n k (Nat.lt_succ_of_le (Nat.le_of_succ_le hk))]
    show cond (Nat.beq k n) (K.neg (c i)) (cond (Nat.beq i (k + 1)) K.one K.zero) = indK (toSemi K) (decide (i = k + 1))
    rw [LibDetAlt.beq_ne (Nat.ne_of_lt (Nat.lt_of_succ_le hk))]
    cases Nat.decEq i (k + 1) with
    | isTrue e2 => rw [e2, LibMod.beq_self, decide_eq_true rfl]; rfl
    | isFalse e2 => rw [LibDetAlt.beq_ne e2, decide_eq_false e2]; rfl

theorem it_top (c : Nat → R) (n i : Nat) : it K c n (n + 1) i = K.neg (c i) := by
  show mvec (toSemi K) (n + 1) (comp K c n) (it K c n n) i = _
  have e : mvec (toSemi K) (n + 1) (comp K c n) (it K c n n) i = mvec (toSemi K) (n + 1) (comp K c n) (ev K n) i :=
    sum_ext (toSemi K) _ _ (fun j => by rw [it_e K c n n (Nat.le_refl n) j]) _
  rw [e, mul_e K c n n (Nat.lt_succ_self n)]
  show cond (Nat.beq n n) (K.neg (c i)) _ = _
  rw [LibMod.beq_self]; rfl

/-- **p(C) e₀ = 0** (entries i ≤ n). -/
theorem ch_e0 (c : Nat → R) (n i : Nat) (hi : i < n + 1) :
    K.add (it K c n (n + 1) i) (sum (toSemi K) (fun k => K.mul (c k) (it K c n k i)) (rng (n + 1))) = K.zero := by
  rw [it_top, sum_ext_mem (toSemi K) _ (fun k => K.mul (indK (toSemi K) (decide (k = i))) (c k)) (rng (n + 1))
    (fun k hk => by
      rw [it_e K c n k (Nat.le_of_lt_succ (LibBinom.mem_rng hk)) i]
      show K.mul (c k) (indK (toSemi K) (decide (i = k))) = _
      rw [LibGS.decide_congr (p := i = k) (q := k = i) Eq.symm Eq.symm]
      exact K.mul_comm _ _)]
  rw [LibDetKernel.pick_rng K (n + 1) i hi]
  lib_ring

end LibCompanionCH

#print axioms LibCompanionCH.mul_e
#print axioms LibCompanionCH.it_e
#print axioms LibCompanionCH.it_top
#print axioms LibCompanionCH.ch_e0
