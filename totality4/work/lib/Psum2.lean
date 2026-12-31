/-
  lib/Psum2.lean — T46 shared library, cycle 414 (G84): power sums of the 2×2 companion matrix.

  C = LibCompanion.comp c 1 (2×2), c₁ = −t, c₀ = d:
    s t d k        s_0 = 2, s_1 = t, s_{k+2} = t s_{k+1} − d s_k        (same recurrence as agent1 lang/SymNLocal.psum)
    ptr_one        tr C = −c_n  (trace column by column)
    tr_pow2        tr C^k = s_k (trace of Matrix.mpow)
  (n = 1 case of PowSumRec.psum_rec, NewtonGen.ptr_zero.)
  Lean 4 core only, no axioms.
-/
import lib.NewtonGen

namespace LibPsum2
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCompanion LibCompanionCH LibCompanionCH2

variable {R : Type} (K : CRing R)

def s (t d : R) : Nat → R
  | 0 => K.add K.one K.one
  | 1 => t
  | k + 2 => K.add (K.mul t (s t d (k + 1))) (K.neg (K.mul d (s t d k)))

theorem ptr_one (c : Nat → R) (n : Nat) : LibPowSumRec.ptr K c n 1 = K.neg (c n) := by
  unfold LibPowSumRec.ptr
  refine Eq.trans (sum_ext_mem (toSemi K) _ (fun i => comp K c n i i) (rng (n + 1)) (fun i hi =>
    mul_e K c n i (LibBinom.mem_rng hi) i)) ?_
  exact LibCompanionTr.tr_comp K c n

theorem ptr_s (c : Nat → R) (t d : R) (h1 : c 1 = K.neg t) (h0 : c 0 = d) :
    ∀ k, LibPowSumRec.ptr K c 1 k = s K t d k ∧ LibPowSumRec.ptr K c 1 (k + 1) = s K t d (k + 1)
  | 0 => ⟨by rw [LibNewtonGen.ptr_zero]; show K.add K.one (K.add K.one K.zero) = K.add K.one K.one; lib_ring,
      by rw [ptr_one, h1]; show K.neg (K.neg t) = t; lib_ring⟩
  | k + 1 => by
    have ⟨i0, i1⟩ := ptr_s c t d h1 h0 k
    refine ⟨i1, ?_⟩
    have hr := LibPowSumRec.psum_rec K c 1 k
    rw [LibDetRankOne.sum_snoc, LibDetRankOne.sum_snoc] at hr
    have hr' : K.add (LibPowSumRec.ptr K c 1 (k + 2))
        (K.add (K.add K.zero (K.mul (c 0) (LibPowSumRec.ptr K c 1 k))) (K.mul (c 1) (LibPowSumRec.ptr K c 1 (k + 1)))) = K.zero := hr
    rw [i0, i1, h0, h1] at hr'
    show LibPowSumRec.ptr K c 1 (k + 2) = K.add (K.mul t (s K t d (k + 1))) (K.neg (K.mul d (s K t d k)))
    generalize LibPowSumRec.ptr K c 1 (k + 2) = P at hr' ⊢
    generalize s K t d (k + 1) = A at hr' ⊢
    generalize s K t d k = B at hr' ⊢
    rw [show P = K.add (K.add P (K.add (K.add K.zero (K.mul d B)) (K.mul (K.neg t) A))) (K.add (K.mul t A) (K.neg (K.mul d B))) by
      lib_ring, hr']
    lib_ring

/-- **tr C^k = s_k** (2×2 companion matrix, c₁ = −t, c₀ = d). -/
theorem tr_pow2 (c : Nat → R) (t d : R) (h1 : c 1 = K.neg t) (h0 : c 0 = d) (k : Nat) :
    trace (toSemi K) 2 (mpow (toSemi K) 2 (comp K c 1) k) = s K t d k := by
  rw [← LibPowTrace.ptr_trace K c 1 k]; exact (ptr_s K c t d h1 h0 k).1

end LibPsum2

#print axioms LibPsum2.ptr_one
#print axioms LibPsum2.tr_pow2

#print axioms LibPsum2.ptr_s
