/-
  lib/TrForm.lean — T46 shared library (G1644): the trace form of ℤ[ζ_ℓ] (ℓ = n + 2 prime, n ≥ 1).
  With σ = σ_{−1} = σ_{ℓ−1} and A = Σ_{i≤n} a_i ζ^i,
  Tr(A·σA) = Σ_{i,j≤n} a_i a_j (ℓ·[i = j] − 1).

    hab_m1      (ℓ − 1)(ℓ − 1) = 1 + n·ℓ
    tr_ij       Tr(ζ^(i + (ℓ−1)j)) = ℓ·[i = j] − 1   (i, j ≤ n)
    sig_decomp  σ_a A = Σ_j a_j (ζ^a)^j
    tr_form     Tr(A·σ_{−1}A) = Σ_i Σ_j a_i a_j (ℓ[i = j] − 1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormGal
import lib.NormAdj

namespace LibTrForm
open DetChain LibRing LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibQuotEval LibHeckeHom LibSum LibSemi LibMat LibDet
  LibSigmaPhi LibQNorm LibTracePhi LibTraceGal LibLegSum

variable (n : Nat)

theorem hab_m1 : (n + 1) * (n + 1) = 1 + n * (n + 2) := by lib_nat

/-- the weight ℓ·[i = j] − 1 -/
def wt (i j : Nat) : Int := LibInt.intR.add (LibInt.intR.mul (Int.ofNat (n + 2)) (idM LibInt.intR i j)) (LibInt.intR.neg 1)

theorem tr_ij (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) (i j : Nat) (hi : i ≤ n) (hj : j ≤ n) :
    trP n (pw (phiR n) (tt LibInt.intR n) (i + (n + 1) * j)) = wt n i j := by
  cases Nat.decEq i j with
  | isTrue e =>
    rw [e, show j + (n + 1) * j = j * (n + 2) by lib_nat, LibTracePow.trP_tpow_mult n hn j]
    unfold wt; rw [LibNormChar.idM_eq LibInt.intR j]
    show Int.ofNat (n + 1) = LibInt.intR.add (LibInt.intR.mul (Int.ofNat (n + 1 + 1)) LibInt.intR.one) (LibInt.intR.neg LibInt.intR.one)
    rw [show Int.ofNat (n + 1 + 1) = LibInt.intR.add (Int.ofNat (n + 1)) LibInt.intR.one from rfl]
    generalize Int.ofNat (n + 1) = u; lib_ring
  | isFalse e =>
    unfold wt; rw [LibNormChar.idM_ne LibInt.intR e]
    have hm1 : trP n (pw (phiR n) (tt LibInt.intR n) (i + (n + 1) * j)) = -1 := by
      cases Nat.lt_or_ge j i with
      | inl h =>
        obtain ⟨d, hd⟩ := LibKumRing.le_split (j + 1) i h
        refine LibTracePow.trP_tpow n hn hl _ j (d + 1) (by rw [hd]; lib_nat) (Nat.succ_pos d) ?_
        have h1 : d + 1 ≤ i := by rw [hd]; show d + 1 ≤ d + (j + 1); lib_nat_le
        exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_le_of_lt hi (by show n + 1 ≤ n + 2; lib_nat_le))
      | inr h =>
        have h' : i < j := Nat.lt_of_le_of_ne h e
        obtain ⟨d, hd⟩ := LibKumRing.le_split (i + 1) j h'
        obtain ⟨f, hf⟩ := LibKumRing.le_split (d + 1) n (by
          have : d + (i + 1) ≤ n := by rw [← hd]; exact hj
          exact Nat.le_trans (by show d + 1 ≤ d + (i + 1); lib_nat_le) this)
        refine LibTracePow.trP_tpow n hn hl _ (i + d) (f + 2) (by rw [hd, hf]; lib_nat) (Nat.succ_pos _) ?_
        rw [hf]; show f + 2 + 1 ≤ f + (d + 1) + 2; lib_nat_le
    rw [hm1]; rfl

theorem sig_decomp (hn : 1 ≤ n) (a b q : Nat) (hab : a * b = 1 + q * (n + 2)) (A : TP Int n) :
    sig n a A = sum (toSemi (phiR n)) (fun k => (phiR n).mul (mono LibInt.intR n 0 (coeff LibInt.intR n A k))
      (pw (phiR n) (pw (phiR n) (tt LibInt.intR n) a) k)) (rng (n + 1)) := by
  have hd := decomp_sum LibInt.intR n (phig n) (phig_supp n) hn A
  have hs := sig_hom n hn a b q hab
  refine (congrArg (sig n a) hd).trans ((LibNormHom.hom_sum (phiR n) (phiR n) (sig n a) hs _ _).trans ?_)
  apply sum_ext (toSemi (phiR n)); intro k
  show sig n a ((phiR n).mul (mono LibInt.intR n 0 (coeff LibInt.intR n A k)) (pw (phiR n) (tt LibInt.intR n) k)) = _
  rw [hs.2.2.2, sig_c, castZ_phi, LibFrobCyc.hom_pw (phiR n) (phiR n) _ hs, sig_t n hn a]

theorem term (i j : Nat) (c d : Int) :
    (phiR n).mul ((phiR n).mul (mono LibInt.intR n 0 c) (pw (phiR n) (tt LibInt.intR n) i))
      ((phiR n).mul (mono LibInt.intR n 0 d) (pw (phiR n) (pw (phiR n) (tt LibInt.intR n) (n + 1)) j))
    = (phiR n).mul (mono LibInt.intR n 0 (LibInt.intR.mul c d)) (pw (phiR n) (tt LibInt.intR n) (i + (n + 1) * j)) := by
  rw [← LibNormAdj.mono_mul LibInt.intR n (phig n) (phig_supp n), ← LibEuler.pw_mul_r, LibEuler.pw_add_r]
  generalize mono LibInt.intR n 0 c = u; generalize mono LibInt.intR n 0 d = v
  generalize pw (phiR n) (tt LibInt.intR n) i = x; generalize pw (phiR n) (tt LibInt.intR n) ((n + 1) * j) = y; lib_ring

/-- **The trace form: Tr(A·σ_{−1}A) = Σ_{i,j} a_i a_j (ℓ[i = j] − 1).** -/
theorem tr_form (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) (A : TP Int n) :
    trP n ((phiR n).mul A (sig n (n + 1) A))
      = sum (toSemi LibInt.intR) (fun i => sum (toSemi LibInt.intR) (fun j =>
          LibInt.intR.mul (LibInt.intR.mul (coeff LibInt.intR n A i) (coeff LibInt.intR n A j)) (wt n i j)) (rng (n + 1))) (rng (n + 1)) := by
  have hd := decomp_sum LibInt.intR n (phig n) (phig_supp n) hn A
  have e1 := sig_decomp n hn (n + 1) (n + 1) n (hab_m1 n) A
  have e2 : (phiR n).mul A (sig n (n + 1) A) = (phiR n).mul
      (sum (toSemi (phiR n)) (fun k => (phiR n).mul (mono LibInt.intR n 0 (coeff LibInt.intR n A k)) (pw (phiR n) (tt LibInt.intR n) k)) (rng (n + 1)))
      (sig n (n + 1) A) := congrArg (fun X => (phiR n).mul X (sig n (n + 1) A)) hd
  rw [e2, e1]
  rw [show (phiR n).mul (sum (toSemi (phiR n)) (fun k => (phiR n).mul (mono LibInt.intR n 0 (coeff LibInt.intR n A k)) (pw (phiR n) (tt LibInt.intR n) k)) (rng (n + 1)))
        (sum (toSemi (phiR n)) (fun k => (phiR n).mul (mono LibInt.intR n 0 (coeff LibInt.intR n A k)) (pw (phiR n) (pw (phiR n) (tt LibInt.intR n) (n + 1)) k)) (rng (n + 1)))
      = sum (toSemi (phiR n)) (fun i => sum (toSemi (phiR n)) (fun j => (phiR n).mul
          ((phiR n).mul (mono LibInt.intR n 0 (coeff LibInt.intR n A i)) (pw (phiR n) (tt LibInt.intR n) i))
          ((phiR n).mul (mono LibInt.intR n 0 (coeff LibInt.intR n A j)) (pw (phiR n) (pw (phiR n) (tt LibInt.intR n) (n + 1)) j))) (rng (n + 1))) (rng (n + 1))
      from sum_mul_sum (toSemi (phiR n)) _ _ _ _, tr_qsum]
  apply sum_ext_mem (toSemi LibInt.intR); intro i hi
  rw [tr_qsum]
  apply sum_ext_mem (toSemi LibInt.intR); intro j hj
  show trP n ((phiR n).mul ((phiR n).mul _ _) ((phiR n).mul _ _)) = _
  rw [term, trP_cmul, tr_ij n hn hl i j (Nat.le_of_lt_succ (LibBinom.mem_rng hi)) (Nat.le_of_lt_succ (LibBinom.mem_rng hj))]

end LibTrForm

#print axioms LibTrForm.tr_ij
#print axioms LibTrForm.sig_decomp
#print axioms LibTrForm.term
#print axioms LibTrForm.tr_form

#print axioms LibTrForm.hab_m1
