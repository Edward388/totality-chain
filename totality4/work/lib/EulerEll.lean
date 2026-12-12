/-
  lib/EulerEll.lean — T46 shared library (G1734): Euler's criterion for ℓ-th powers in 𝔽_p
  (p = k m + 1 prime, k m = ℓE, ℓ = n + 2): for x ≠ 0,  x^E = 1 ⇔ x = y^ℓ.

    pow_ell_crit   x = y^ℓ ⇒ x^E = 1
    crit_pow_ell   x^E = 1 ⇒ ∃ y, x = y^ℓ   (primitive root)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RatSym
import lib.PrimGen
import lib.FpPrimRoot
import lib.PrimRoot

namespace LibEulerEll
open DetChain LibRing LibMod LibZp LibEulerCrit LibOrd

variable (n m : Nat) (hp : Prime1 (k m)) (E : Nat) (hE : k m = (n + 2) * E)

include hp hE in
/-- **x = y^ℓ ≠ 0 ⇒ x^E = 1.** -/
theorem pow_ell_crit (y : ZN (k m)) (hy : y ≠ (znR (k m)).zero) : pw (znR (k m)) (pw (znR (k m)) y (n + 2)) E = (znR (k m)).one := by
  rw [← LibEuler.pw_mul_r, ← hE]; exact LibRatSym.fq_pow_q1 (k m) hp y hy

theorem lt_mul_s (r N : Nat) (h : r < N) : ∀ e, r * (e + 1) < N * (e + 1)
  | 0 => by show 0 + r < 0 + N; rw [Nat.zero_add, Nat.zero_add]; exact h
  | e + 1 => Nat.add_lt_add (lt_mul_s r N h e) h

theorem lt_mul_r (r N : Nat) (h : r < N) : ∀ E, 0 < E → r * E < N * E
  | 0, h0 => absurd h0 (Nat.lt_irrefl 0)
  | e + 1, _ => lt_mul_s r N h e

include hp hE in
/-- **x ≠ 0, x^E = 1 ⇒ x is an ℓ-th power.** -/
theorem crit_pow_ell (x : ZN (k m)) (hx : x ≠ (znR (k m)).zero) (h : pw (znR (k m)) x E = (znR (k m)).one) :
    ∃ y, x = pw (znR (k m)) y (n + 2) := by
  let F := znR (k m)
  obtain ⟨g, hg, ho⟩ := LibFpPrimRoot.prim_root_Fp m hp
  obtain ⟨j, _, hj⟩ := LibPrimGen.gen_all F (zp_noZD (k m) hp) hg ho (LibFpPrimRoot.unitsZ m)
    (LibFpPrimRoot.len_unitsZ m) (fun y hy => LibFpPrimRoot.mem_unitsZ m hy) x hx
  have hs := spec (n + 2) j
  have hr := md_lt (Nat.succ_pos (n + 1)) j
  generalize md (n + 2) j = r at hs hr
  generalize dv (n + 2) j = a at hs
  have hE0 : 0 < E := by
    cases E with
    | zero => exact Nat.noConfusion (hE : k m = 0)
    | succ e => exact Nat.succ_pos e
  have hgK : pw F g (k m) = F.one := (LibPrimRoot.pw_eq F g (k m)).symm.trans ho.2.1
  have hxE : pw F g (r * E) = F.one := by
    have ex : ((n + 2) * a + r) * E = k m * a + r * E := by rw [hE]; lib_nat
    rw [← hj, hs, ← LibEuler.pw_mul_r, ex, LibEuler.pw_add_r, LibEuler.pw_mul_r, hgK, LibFermat.pw_one] at h
    rw [← h]; show _ = F.mul F.one _; generalize pw F g (r * E) = u; lib_ring
  cases r with
  | zero =>
    refine ⟨pw F g a, ?_⟩
    rw [← hj, hs, ← LibEuler.pw_mul_r, Nat.mul_comm]; rfl
  | succ r' =>
    have hlt : (r' + 1) * E < k m := by rw [hE]; exact lt_mul_r (r' + 1) (n + 2) hr E hE0
    have hpos : 0 < (r' + 1) * E := by
      rw [Nat.succ_mul]; exact Nat.lt_of_lt_of_le hE0 (Nat.le_add_left E (r' * E))
    exact absurd ((LibPrimRoot.pw_eq F g _).trans hxE) (ho.2.2 _ hpos hlt)

end LibEulerEll

#print axioms LibEulerEll.lt_mul_s
#print axioms LibEulerEll.lt_mul_r
#print axioms LibEulerEll.pow_ell_crit
#print axioms LibEulerEll.crit_pow_ell
