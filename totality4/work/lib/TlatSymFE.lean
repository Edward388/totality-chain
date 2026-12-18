/-
  lib/TlatSymFE.lean — T46 shared library: the functional equation of the Sym^m Euler factor for every m, from the
  duality of lib/EsymDual applied to the root list of lib/TlatSymEsym. Swapping the two Satake parameters gives the
  list paired with the original one, each pair of entries multiplying to d^{i+j}.
    paired_rts   paired (d^{i+j}) (rts al be i j) (rts be al i j)
    sym_fe       for k + r = m + 1:  e_k(rts be al m 0) · d^{tri m} = (d^m)^k · e_r(rts al be m 0)
    sym_fe_top   k = m + 1, r = 0: the top coefficient relation
  This is the general form of the relations e_3 = d^2 e_2, e_4 = d^6 e_1 of lib/TlatSym4 and e_4 = d^5 e_2,
  e_5 = d^10 e_1 of lib/TlatSym5.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymRevL

namespace LibTlatSymFE
open DetChain LibRing LibNewton LibTlatSymEsym LibEsymDual LibTlatUpPowMix

section
variable {V : Type} (K : CRing V)

/-- **Swapping the parameters gives the paired list.** -/
theorem paired_rts (al be : V) : ∀ (i j : Nat),
    paired K (LibTlatUpPow.pw K (K.mul al be) (i + j)) (rts K al be i j) (rts K be al i j)
  | 0, j => by
    refine And.intro ?_ trivial
    show K.mul (LibTlatUpPow.pw K be j) (LibTlatUpPow.pw K al j)
      = LibTlatUpPow.pw K (K.mul al be) (0 + j)
    rw [show 0 + j = j from by lib_nat, pw_mul K al be j]
    lib_ring
  | i + 1, j => by
    refine And.intro ?_ ?_
    · show K.mul (K.mul (LibTlatUpPow.pw K al (i + 1)) (LibTlatUpPow.pw K be j))
          (K.mul (LibTlatUpPow.pw K be (i + 1)) (LibTlatUpPow.pw K al j))
        = LibTlatUpPow.pw K (K.mul al be) (i + 1 + j)
      rw [pw_mul K al be (i + 1 + j), pw_add K al (i + 1) j, pw_add K be (i + 1) j]
      lib_ring
    · have h := paired_rts al be i (j + 1)
      rw [show i + (j + 1) = i + 1 + j from by lib_nat] at h
      exact h

/-- **The functional equation of the Sym^m factor.** -/
theorem sym_fe (al be : V) (m k r : Nat) (h : m + 1 = k + r) :
    K.mul (esym K (rts K be al m 0) k) (LibTlatUpPow.pw K (K.mul al be) (LibTlatSymDual.tri m))
      = K.mul (LibTlatUpPow.pw K (LibTlatUpPow.pw K (K.mul al be) m) k)
        (esym K (rts K al be m 0) r) := by
  have hp : paired K (LibTlatUpPow.pw K (K.mul al be) m) (rts K al be m 0) (rts K be al m 0) := by
    have h0 := paired_rts K al be m 0
    rw [show m + 0 = m from rfl] at h0
    exact h0
  have hl : (rts K al be m 0).length = k + r := by rw [rts_len K al be m 0]; exact h
  have hd := esym_dual K (LibTlatUpPow.pw K (K.mul al be) m) k r
    (rts K al be m 0) (rts K be al m 0) hp hl
  rw [LibTlatSymEsym.pr_eq K al be m 0, LibTlatSymDual.pr_val K al be m] at hd
  exact hd

/-- **The top case k = m + 1, r = 0.** -/
theorem sym_fe_top (al be : V) (m : Nat) :
    K.mul (esym K (rts K be al m 0) (m + 1)) (LibTlatUpPow.pw K (K.mul al be) (LibTlatSymDual.tri m))
      = LibTlatUpPow.pw K (LibTlatUpPow.pw K (K.mul al be) m) (m + 1) := by
  rw [sym_fe K al be m (m + 1) 0 rfl,
    show esym K (rts K al be m 0) 0 = K.one from LibEsymRevL.esym_nil_zero K (rts K al be m 0)]
  show K.mul (LibTlatUpPow.pw K (LibTlatUpPow.pw K (K.mul al be) m) (m + 1)) K.one = _
  lib_ring
end

end LibTlatSymFE

#print axioms LibTlatSymFE.paired_rts
#print axioms LibTlatSymFE.sym_fe
#print axioms LibTlatSymFE.sym_fe_top
