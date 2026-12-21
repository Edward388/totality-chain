/-
  lib/Companion.lean — T46 shared library, cycle 365 (G39): determinant of the companion matrix.

    comp c n       (n+1)×(n+1):  C_{i+1,i} = 1,  C_{i,n} = −c_i,  all else 0
    det_comp       det C = (−1)^n · (−c_0)  = (−1)^{n+1} c_0
  (The first row is nonzero only in column n (DetKernel.det_row0_single), and that minor is the identity matrix.)
  Lean 4 core only, no axioms.
-/
import lib.DetRank

namespace LibCompanion
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet

variable {R : Type} (K : CRing R)

def comp (c : Nat → R) (n : Nat) : Nat → Nat → R := fun i j =>
  cond (Nat.beq j n) (K.neg (c i)) (cond (Nat.beq i (j + 1)) K.one K.zero)

/-- **det C = (−1)^n (−c₀).** -/
theorem det_comp (c : Nat → R) (n : Nat) : det K (n + 1) (comp K c n) = K.mul (sg K n) (K.neg (c 0)) := by
  rw [LibDetKernel.det_row0_single K n (comp K c n) n (Nat.lt_succ_self n) (fun j hj hjn => by
    show cond (Nat.beq j n) _ (cond (Nat.beq 0 (j + 1)) K.one K.zero) = K.zero
    rw [LibDetAlt.beq_ne hjn, LibDetAlt.beq_ne (fun e => Nat.noConfusion e)]; rfl)]
  have hm : det K n (minor (comp K c n) n) = K.one := by
    rw [← det_ident K n]
    exact det_ext K n _ _ (fun i k _ hk => by
      show cond (Nat.beq (cond (Nat.blt k n) k (k + 1)) n) _ (cond (Nat.beq (i + 1) (cond (Nat.blt k n) k (k + 1) + 1)) K.one K.zero)
        = indK (toSemi K) (decide (i = k))
      rw [LibDetAlt.blt_true hk]
      show cond (Nat.beq k n) (K.neg (c (i + 1))) (cond (Nat.beq (i + 1) (k + 1)) K.one K.zero) = _
      rw [LibDetAlt.beq_ne (Nat.ne_of_lt hk)]
      cases Nat.decEq i k with
      | isTrue e => rw [e, LibMod.beq_self, decide_eq_true rfl]; rfl
      | isFalse e => rw [LibDetAlt.beq_ne (fun h => e (Nat.succ.inj h)), decide_eq_false e]; rfl)
  rw [hm]
  show K.mul (K.mul (sg K n) (cond (Nat.beq n n) (K.neg (c 0)) _)) K.one = _
  rw [LibMod.beq_self]; show K.mul (K.mul (sg K n) (K.neg (c 0))) K.one = _; lib_ring

end LibCompanion

#print axioms LibCompanion.det_comp
