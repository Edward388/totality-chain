/-
  lib/TrClosed.lean — T46 shared library (G1645a): closed form of the trace form of ℤ[ζ_ℓ] (ℓ = n + 2 prime, n ≥ 1):
  Tr(A·σ_{−1}A) = ℓ·Σ_{i≤n} a_i² − (Σ_{i≤n} a_i)².

    sum_delta_r   Σ_{j<m} f j·[i = j] = f i   (i < m)
    row_sum       Σ_j a_i a_j (ℓ[i=j] − 1) = ℓ a_i² − a_i·S
    tr_closed     Tr(A·σ_{−1}A) = ℓ·Q − S²
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TrForm

namespace LibTrClosed
open DetChain LibRing LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibSum LibSemi LibMat LibDet LibSigmaPhi LibTracePhi LibTrForm

theorem sum_delta_r (m : Nat) (f : Nat → Int) (i : Nat) (hi : i < m) :
    sum (toSemi LibInt.intR) (fun j => LibInt.intR.mul (f j) (idM LibInt.intR i j)) (rng m) = f i := by
  have h := mmul_ident_r (toSemi LibInt.intR) m (fun _ j => f j) 0 hi
  refine Eq.trans ?_ h
  apply sum_ext (toSemi LibInt.intR); intro j
  show LibInt.intR.mul (f j) (idM LibInt.intR i j) = LibInt.intR.mul (f j) (idM LibInt.intR j i)
  rw [LibTraceSum.idM_symm LibInt.intR i j]

variable (n : Nat)

theorem row_sum (s : Nat → Int) (i : Nat) (hi : i < n + 1) :
    sum (toSemi LibInt.intR) (fun j => LibInt.intR.mul (LibInt.intR.mul (s i) (s j)) (wt n i j)) (rng (n + 1))
      = LibInt.intR.add (LibInt.intR.mul (Int.ofNat (n + 2)) (LibInt.intR.mul (s i) (s i)))
          (LibInt.intR.neg (LibInt.intR.mul (s i) (sum (toSemi LibInt.intR) s (rng (n + 1))))) := by
  have e : ∀ j, LibInt.intR.mul (LibInt.intR.mul (s i) (s j)) (wt n i j)
      = LibInt.intR.add (LibInt.intR.mul (LibInt.intR.mul (Int.ofNat (n + 2)) (s i)) (LibInt.intR.mul (s j) (idM LibInt.intR i j)))
          (LibInt.intR.neg (LibInt.intR.mul (s i) (s j))) := fun j => by
    unfold wt
    generalize s i = a; generalize s j = b; generalize idM LibInt.intR i j = d; generalize Int.ofNat (n + 2) = l
    show LibInt.intR.mul (LibInt.intR.mul a b) (LibInt.intR.add (LibInt.intR.mul l d) (LibInt.intR.neg LibInt.intR.one)) = _
    lib_ring
  rw [sum_ext (toSemi LibInt.intR) _ _ e]
  refine (LibSum.sum_add (toSemi LibInt.intR) _ _ _).trans ?_
  have h1 : sum (toSemi LibInt.intR) (fun j => LibInt.intR.mul (LibInt.intR.mul (Int.ofNat (n + 2)) (s i)) (LibInt.intR.mul (s j) (idM LibInt.intR i j))) (rng (n + 1))
      = LibInt.intR.mul (LibInt.intR.mul (Int.ofNat (n + 2)) (s i)) (s i) :=
    (mul_sum (toSemi LibInt.intR) _ (fun j => LibInt.intR.mul (s j) (idM LibInt.intR i j)) _).symm.trans
      (congrArg (LibInt.intR.mul _) (sum_delta_r (n + 1) s i hi))
  have h2 : sum (toSemi LibInt.intR) (fun j => LibInt.intR.neg (LibInt.intR.mul (s i) (s j))) (rng (n + 1))
      = LibInt.intR.neg (LibInt.intR.mul (s i) (sum (toSemi LibInt.intR) s (rng (n + 1)))) :=
    (LibSum.sum_neg LibInt.intR (fun j => LibInt.intR.mul (s i) (s j)) _).trans
      (congrArg LibInt.intR.neg (mul_sum (toSemi LibInt.intR) (s i) s _).symm)
  show LibInt.intR.add (sum (toSemi LibInt.intR) _ (rng (n + 1))) (sum (toSemi LibInt.intR) _ (rng (n + 1))) = _
  rw [h1, h2]
  generalize s i = a; generalize Int.ofNat (n + 2) = l; generalize sum (toSemi LibInt.intR) s (rng (n + 1)) = S; lib_ring

/-- **Tr(A·σ_{−1}A) = ℓ·Σ a_i² − (Σ a_i)².** -/
theorem tr_closed (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) (A : TP Int n) :
    trP n ((phiR n).mul A (sig n (n + 1) A))
      = LibInt.intR.add (LibInt.intR.mul (Int.ofNat (n + 2))
          (sum (toSemi LibInt.intR) (fun i => LibInt.intR.mul (coeff LibInt.intR n A i) (coeff LibInt.intR n A i)) (rng (n + 1))))
          (LibInt.intR.neg (LibInt.intR.mul (sum (toSemi LibInt.intR) (coeff LibInt.intR n A) (rng (n + 1)))
            (sum (toSemi LibInt.intR) (coeff LibInt.intR n A) (rng (n + 1))))) := by
  rw [tr_form n hn hl A, sum_ext_mem (toSemi LibInt.intR) _ _ (rng (n + 1)) (fun i hi => row_sum n (coeff LibInt.intR n A) i (LibBinom.mem_rng hi))]
  refine (LibSum.sum_add (toSemi LibInt.intR) _ _ _).trans ?_
  have h1 := (mul_sum (toSemi LibInt.intR) (Int.ofNat (n + 2)) (fun i => LibInt.intR.mul (coeff LibInt.intR n A i) (coeff LibInt.intR n A i)) (rng (n + 1))).symm
  have h2 := (LibSum.sum_neg LibInt.intR (fun i => LibInt.intR.mul (coeff LibInt.intR n A i) (sum (toSemi LibInt.intR) (coeff LibInt.intR n A) (rng (n + 1)))) (rng (n + 1))).trans
    (congrArg LibInt.intR.neg (sum_mul (toSemi LibInt.intR) (sum (toSemi LibInt.intR) (coeff LibInt.intR n A) (rng (n + 1))) (coeff LibInt.intR n A) (rng (n + 1))).symm)
  exact congr (congrArg LibInt.intR.add h1) h2

end LibTrClosed

#print axioms LibTrClosed.sum_delta_r
#print axioms LibTrClosed.row_sum
#print axioms LibTrClosed.tr_closed
