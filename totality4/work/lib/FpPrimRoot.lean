/-
  lib/FpPrimRoot.lean — T46 shared library, cycle 86: primitive roots of 𝔽_p (p = 2m + 3 prime).

    unitsZ m                 allZN m with 0 removed (duplicate-free, length p − 1)
    prim_root_Fp             ∃ g ≠ 0, IsOrd g (p − 1)      — g generates 𝔽_p^×
  (agent3 LANGLANDS: "χ(x) = (−1)^k — needs cyclicity of (ℤ/p)^×", "a primitive root"; agent1 FinCyclo.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PrimRoot
import lib.FFInst

namespace LibFpPrimRoot
open DetChain LibRing LibSum LibSemi LibPoly LibLegSum LibDist LibMod LibEulerCrit LibOrd LibZp

variable (m : Nat) (hp : Prime1 (k m))

def unitsZ : List (ZN (k m)) := filt (fun x => !decide (x = (znR (k m)).zero)) (allZN m)

theorem len_unitsZ : (unitsZ m).length = k m := by
  have h := len_filt_ne (znR (k m)).zero (allZN m) (onehot_allZN m natS _)
  rw [LibJac.len_allZN m] at h
  exact Nat.succ.inj h

theorem mem_unitsZ {x : ZN (k m)} (hx : x ≠ (znR (k m)).zero) : x ∈ unitsZ m :=
  filt_mem (LibFFInst.mem_allZN m x) (by
    cases h : decide (x = (znR (k m)).zero) with
    | false => rfl
    | true => exact absurd (of_decide_eq_true h) hx)

theorem ne_of_mem_unitsZ {x : ZN (k m)} (hx : x ∈ unitsZ m) : x ≠ (znR (k m)).zero := by
  have h := (mem_filt hx).2
  intro e
  rw [e] at h
  have : decide ((znR (k m)).zero = (znR (k m)).zero) = true := decide_eq_true rfl
  rw [this] at h; exact Bool.noConfusion h

include hp in
/-- **Primitive root of 𝔽_p.** -/
theorem prim_root_Fp : ∃ g, g ≠ (znR (k m)).zero ∧ IsOrd (toSemi (znR (k m))) g (k m) := by
  obtain ⟨g, hg, ho⟩ := LibPrimRoot.prim_root (znR (k m)) (LibZp.zp_noZD (k m) hp) (LibCubicCrit.one_ne_zero' m)
    (unitsZ m) (dist_filt _ (LibFFInst.dist_allZN m)) (fun x hx => mem_unitsZ m hx)
    (fun x hx => by rw [len_unitsZ]; exact LibFermat.fermat_unit (k m) hp x (ne_of_mem_unitsZ m hx))
  rw [len_unitsZ] at ho
  exact ⟨g, ne_of_mem_unitsZ m hg, ho⟩

end LibFpPrimRoot

#print axioms LibFpPrimRoot.len_unitsZ
#print axioms LibFpPrimRoot.prim_root_Fp

#print axioms LibFpPrimRoot.mem_unitsZ
#print axioms LibFpPrimRoot.ne_of_mem_unitsZ
