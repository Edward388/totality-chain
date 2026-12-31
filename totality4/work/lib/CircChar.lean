/-
  lib/CircChar.lean — T46 shared library, cycle 726 (G615): det(I − xC_n) = 1 − xⁿ (G391).

    c_circ_mid    0 < k < n ⇒ c_k(C_n) = 0
    c_circ_top    c_n(C_n) = (−1)^{n−1}
    circ_char     det(I − xC_n) = 1 − xⁿ
  Lean 4 core only, no axioms.
-/
import lib.CircMinors

namespace LibCircChar
open DetChain LibRing LibSum LibDet LibPrincMinor LibDegSubsets LibCircPerm LibCircMinors

variable {R : Type} (K : CRing R)

theorem c_circ_mid (n' k : Nat) (hk0 : 0 < k) (hk : k < n' + 1) : LibCharPolyC.c K k (n' + 1) (Cn K (n' + 1)) = K.zero := by
  rw [LibCoefMinors.c_minors]
  rw [LibCoefMinors.SG_congr_cnt K (n' + 1) k _ (fun _ => K.zero) (fun f hf => by
    -- one true index: the first element of selL
    have hlen : 0 < lenL (selL (n' + 1) f) := by rw [hf]; exact hk0
    have ht := LibTriCoefAll.nth_all _ _ 0 (sel_true (n' + 1) f) hlen
    have hlt := LibTriCoefAll.nth_all _ _ 0 (selL_lt (n' + 1) f) hlen
    -- one false index
    rcases search_false f (n' + 1) with ⟨r, hr, hfr⟩ | hall
    · exact PM_circ_zero K n' f _ r hlt hr ht hfr
    · exfalso
      have := (selL_all (n' + 1) f hall).1
      rw [hf] at this; rw [this] at hk; exact Nat.lt_irrefl _ hk)]
  exact SG_zero K (n' + 1) k

theorem c_circ_top (n' : Nat) : LibCharPolyC.c K (n' + 1) (n' + 1) (Cn K (n' + 1)) = sg K n' := by
  rw [LibCoefMinorsCor.c_top, det_C]

/-- **det(I − xC_n) = 1 − xⁿ.** -/
theorem circ_char (n' : Nat) (x : R) : det K (n' + 1) (LibEulerSum.imx K (Cn K (n' + 1)) x) = K.add K.one (K.neg (pw K x (n' + 1))) := by
  rw [LibCharPolyC.char_std, sum_rng_succ, LibDetKernel.sum_split0 K n']
  have hmid : sum (toSemi K) (fun k => K.mul (K.mul (sg K (k + 1)) (pw K x (k + 1))) (LibCharPolyC.c K (k + 1) (n' + 1) (Cn K (n' + 1)))) (rng n') = K.zero := by
    refine (sum_ext_mem (toSemi K) _ (fun _ => K.zero) _ (fun k hk => by
      rw [c_circ_mid K n' (k + 1) (Nat.succ_pos k) (Nat.succ_lt_succ (LibBinom.mem_rng hk))]
      generalize K.mul (sg K (k + 1)) (pw K x (k + 1)) = y; lib_ring)).trans (sum_zero (toSemi K) _)
  rw [hmid, LibTraceDet.c_zero_any, c_circ_top]
  have sq := LibPrincMinor.sg_sq K n'
  show K.add (K.add (K.mul (K.mul K.one K.one) K.one) K.zero) (K.mul (K.mul (K.mul (sg K n') (K.neg K.one)) (pw K x (n' + 1))) (sg K n')) = _
  have e : K.mul (K.mul (K.mul (sg K n') (K.neg K.one)) (pw K x (n' + 1))) (sg K n') = K.mul (K.neg (pw K x (n' + 1))) (K.mul (sg K n') (sg K n')) := by
    generalize sg K n' = s'; generalize pw K x (n' + 1) = p; lib_ring
  rw [e, sq]; generalize pw K x (n' + 1) = p; lib_ring

end LibCircChar

#print axioms LibCircChar.c_circ_mid
#print axioms LibCircChar.circ_char

#print axioms LibCircChar.c_circ_top
