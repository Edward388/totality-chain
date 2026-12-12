/-
  lib/NormAdj.lean — T46 shared library (G1625): every A in R[x]/(G) divides its norm.

    adjB A       the element whose coordinates are the first column of adj(M_A)
    adj_mul      A · adjB A = N(A)   (the constant N(A) = det M_A)
    norm_adj     ∃ β, A·β = N(A)
    unit_of_norm N(A)·d = 1 ⇒ A is a unit
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QNorm
import lib.Adjugate

namespace LibNormAdj
open DetChain LibRing LibNewton LibCvAlg LibTPoly LibKumRing LibKumFrob LibMonicQuot LibQMono LibSum LibSemi LibMat LibDet
  LibLegSum LibQNorm

variable {R : Type} (K : CRing R) (N : Nat) (g : Nat → R) (hg : Supp K g (N + 1))

/-- the cofactor element: coordinates = column 0 of adj(M_A) -/
def adjB (A : TP R N) : TP R N := build N (fun k => LibAdj.adj K (N + 1) (MA K N g hg A) k 0)

/-- **A · adjB A = N(A).** -/
theorem adj_mul (hN : 1 ≤ N) (A : TP R N) :
    (qR K N g hg).mul A (adjB K N g hg A) = mono K N 0 (normQ K N g hg A) :=
  tp_ext K N _ _ (fun i hi => by
    rw [lin K N g hg hN A _ i hi]
    have e1 : sum (toSemi K) (fun k => K.mul (coeff K N ((qR K N g hg).mul A (pw (qR K N g hg) (tt K N) k)) i)
          (coeff K N (adjB K N g hg A) k)) (rng (N + 1))
        = mmul (toSemi K) (N + 1) (MA K N g hg A) (LibAdj.adj K (N + 1) (MA K N g hg A)) i 0 :=
      sum_ext_mem (toSemi K) _ _ (rng (N + 1)) (fun k hk => by
        show K.mul (MA K N g hg A i k) (coeff K N (build N _) k) = _
        rw [coeff_build K N _ k (Nat.le_of_lt_succ (LibBinom.mem_rng hk))]; rfl)
    rw [e1, LibAdj.adj_right K (N + 1) _ i 0 (Nat.lt_succ_of_le hi) (Nat.succ_pos N),
      coeff_mono K (normQ K N g hg A) (Nat.zero_le N) i, shN_dl1 K 0 i, shN_dl_ind K i 0]
    show K.mul (idM K i 0) (det K (N + 1) (MA K N g hg A)) = K.mul (det K (N + 1) (MA K N g hg A)) (idM K i 0)
    generalize idM K i 0 = a; generalize det K (N + 1) (MA K N g hg A) = b; lib_ring)

/-- **Every element divides its norm.** -/
theorem norm_adj (hN : 1 ≤ N) (A : TP R N) :
    ∃ β : TP R N, (qR K N g hg).mul A β = mono K N 0 (normQ K N g hg A) :=
  ⟨adjB K N g hg A, adj_mul K N g hg hN A⟩

theorem mono_mul (a b : R) :
    (qR K N g hg).mul (mono K N 0 a) (mono K N 0 b) = mono K N 0 (K.mul a b) :=
  tp_ext K N _ _ (fun i hi => by
    rw [coeff_cmul K N g hg a, coeff_mono K b (Nat.zero_le N) i, coeff_mono K (K.mul a b) (Nat.zero_le N) i,
      shN_dl1 K 0 i b, shN_dl1 K 0 i (K.mul a b)]
    generalize shN K 0 (dl K K.one) i = u; lib_ring)

/-- **An element whose norm is a unit of R is a unit.** -/
theorem unit_of_norm (hN : 1 ≤ N) (A : TP R N) (d : R) (hd : K.mul (normQ K N g hg A) d = K.one) :
    (qR K N g hg).mul A ((qR K N g hg).mul (adjB K N g hg A) (mono K N 0 d)) = (qR K N g hg).one := by
  rw [← (qR K N g hg).mul_assoc, adj_mul K N g hg hN A, mono_mul K N g hg, hd]; rfl

end LibNormAdj

#print axioms LibNormAdj.adj_mul
#print axioms LibNormAdj.norm_adj
#print axioms LibNormAdj.mono_mul
#print axioms LibNormAdj.unit_of_norm
