/-
  lib/HeckeOpRel0.lean — T46 shared library (G1516, agent1 T51): the operator Hecke relation at the constant term.

    sig_c_eig    σ_c = c ⋆ 1 is a normalized T_p-eigenvector with factor c(p)   (c completely multiplicative)
    op_rel_zero  T_m (T_n a) (0) = Σ_{d ∣ gcd(m,n)} c(d)·(T_(mn/d²) a)(0)
    op_rel_all   together with HeckeOpRel.op_rel: the relation holds at every x ≥ 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeOpRel
import lib.EisConst
import lib.EisBridge

namespace LibHeckeOpRel0
open DetChain LibRing LibSum LibDivs LibDivSum LibFastGcd LibHeckeOpMul

variable {R : Type} (K : CRing R)

theorem sig_c_eig (c : Nat → R) (hc : LibDirTwist.CMult K c) :
    ∀ q, LibPrimePow.Prime q → ∀ m, LibHeckeOp.hk K q (c q) (LibEisGen.e K c (LibDivFun.one1 K)) m
      = K.mul (LibEisGen.e K c (LibDivFun.one1 K) q) (LibEisGen.e K c (LibDivFun.one1 K) m) := fun q hq m => by
  have e := LibEisGen.e_eig K c (LibDivFun.one1 K) hc (LibEisBridge.one1_cmult K) q hq m
  rw [show K.mul (c q) (LibDivFun.one1 K q) = c q by show K.mul (c q) K.one = c q; generalize c q = z; lib_ring] at e
  exact e

theorem op_rel_zero (c a : Nat → R) (hc : LibDirTwist.CMult K c) {m n : Nat} (hm : 0 < m) (hn : 0 < n) :
    T K c m (T K c n a) 0
      = sum (toSemi K) (fun d => K.mul (c d) (T K c (cof m d * cof n d) a 0)) (divs (fgcd m n)) := by
  have hrel := LibHeckeRel.hecke_rel K c (LibEisGen.e K c (LibDivFun.one1 K)) (sig_c_eig K c hc)
    (LibEisGen.e_one K c _ hc (LibEisBridge.one1_cmult K)) hc.1 hc.2 hm hn
  rw [LibEisConst.tn_zero K c _ hm, LibEisConst.tn_zero K c _ hn]
  have e2 : sum (toSemi K) (fun d => K.mul (c d) (T K c (cof m d * cof n d) a 0)) (divs (fgcd m n))
      = sum (toSemi K) (fun d => K.mul (K.mul (c d) (LibEisGen.e K c (LibDivFun.one1 K) (cof m d * cof n d))) (a 0))
          (divs (fgcd m n)) :=
    sum_ext_mem (toSemi K) _ _ _ (fun d hd => by
      obtain ⟨p1, q1⟩ := mem_divs hd
      have hQ : 0 < cof m d * cof n d :=
        Nat.mul_pos (cof_pos hm p1 (LibCRTList.dvd_trans' q1 (fgcd_dvd_left m n)))
          (cof_pos hn p1 (LibCRTList.dvd_trans' q1 (fgcd_dvd_right m n)))
      show K.mul (c d) (T K c (cof m d * cof n d) a 0) = _
      rw [LibEisConst.tn_zero K c a hQ]
      show _ = K.mul (K.mul (c d) (LibDirConv.dconv K c (LibDivFun.one1 K) (cof m d * cof n d))) (a 0)
      generalize c d = C; generalize LibDirConv.dconv K c (LibDivFun.one1 K) (cof m d * cof n d) = E
      generalize a 0 = A; lib_ring)
  rw [e2]
  refine Eq.trans ?_ (LibSum.sum_mul (toSemi K) (a 0) _ (divs (fgcd m n)))
  show _ = K.mul (sum (toSemi K) (fun d => K.mul (c d) (LibEisGen.e K c (LibDivFun.one1 K) (cof m d * cof n d)))
    (divs (fgcd m n))) (a 0)
  rw [← hrel]
  show K.mul (LibDirConv.dconv K c (LibDivFun.one1 K) m) (K.mul (LibDirConv.dconv K c (LibDivFun.one1 K) n) (a 0))
    = K.mul (K.mul (LibDirConv.dconv K c (LibDivFun.one1 K) m) (LibDirConv.dconv K c (LibDivFun.one1 K) n)) (a 0)
  generalize LibDirConv.dconv K c (LibDivFun.one1 K) m = X
  generalize LibDirConv.dconv K c (LibDivFun.one1 K) n = Y
  generalize a 0 = A
  lib_ring

theorem op_rel_all (c a : Nat → R) (hc : LibDirTwist.CMult K c) {m n : Nat} (hm : 0 < m) (hn : 0 < n) (x : Nat) :
    T K c m (T K c n a) x
      = sum (toSemi K) (fun d => K.mul (c d) (T K c (cof m d * cof n d) a x)) (divs (fgcd m n)) := by
  cases x with
  | zero => exact op_rel_zero K c a hc hm hn
  | succ x' => exact LibHeckeOpRel.op_rel K c a hc.1 hc.2 hm hn (Nat.zero_lt_succ x')

end LibHeckeOpRel0

#print axioms LibHeckeOpRel0.sig_c_eig
#print axioms LibHeckeOpRel0.op_rel_zero
#print axioms LibHeckeOpRel0.op_rel_all
