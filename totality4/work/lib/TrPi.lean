/-
  lib/TrPi.lean — T46 shared library (G1660): the trace on ℤ[ζ_ℓ] in coordinates, and Tr((1 − ζ)ℤ[ζ]) ⊆ ℓℤ
  (ℓ = n + 2 prime, n ≥ 1).

    tr_coord      Tr(X) = ℓ·x_0 − Σ_i x_i
    tr_pi         Tr((1 − ζ)A) ∈ ℓℤ
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PiPrime
import lib.TracePow

namespace LibTrPi
open DetChain LibRing LibSum LibSemi LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibTracePhi

variable (n : Nat)

/-- **Tr(X) = ℓ x_0 − Σ x_i.** -/
theorem tr_coord (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) (X : TP Int n) :
    trP n X = LibInt.intR.add (LibInt.intR.mul (Int.ofNat (n + 2)) (coeff LibInt.intR n X 0))
      (LibInt.intR.neg (sum (toSemi LibInt.intR) (coeff LibInt.intR n X) (rng (n + 1)))) := by
  have hd : X = sum (toSemi (phiR n)) (fun k => (phiR n).mul (mono LibInt.intR n 0 (coeff LibInt.intR n X k))
      (pw (phiR n) (tt LibInt.intR n) k)) (rng (n + 1)) := LibQNorm.decomp_sum LibInt.intR n (phig n) (phig_supp n) hn X
  have h1 : trP n X = sum (toSemi LibInt.intR) (fun k => LibInt.intR.mul (coeff LibInt.intR n X k)
      (trP n (pw (phiR n) (tt LibInt.intR n) k))) (rng (n + 1)) := by
    refine (congrArg (trP n) hd).trans ((LibTraceGal.tr_qsum n _ _).trans ?_)
    apply sum_ext (toSemi LibInt.intR); intro k; exact trP_cmul n _ _
  rw [h1, show n + 1 = 1 + n by lib_nat, sum_rng_add, sum_rng_add (toSemi LibInt.intR) (coeff LibInt.intR n X) 1 n,
    LibBinom.sum_rng_one, LibBinom.sum_rng_one]
  have h2 : sum (toSemi LibInt.intR) (fun j => LibInt.intR.mul (coeff LibInt.intR n X (1 + j))
      (trP n (pw (phiR n) (tt LibInt.intR n) (1 + j)))) (rng n)
      = sum (toSemi LibInt.intR) (fun j => LibInt.intR.neg (coeff LibInt.intR n X (1 + j))) (rng n) := by
    apply sum_ext_mem (toSemi LibInt.intR); intro j hj
    rw [LibTracePow.trP_tpow n hn hl (1 + j) 0 (1 + j) (by lib_nat) (by rw [Nat.add_comm]; exact Nat.succ_pos j)
      (by rw [Nat.add_comm]; exact Nat.succ_lt_succ (Nat.lt_trans (LibBinom.mem_rng hj) (Nat.lt_succ_self n)))]
    generalize coeff LibInt.intR n X (1 + j) = u; show LibInt.intR.mul u (LibInt.intR.neg LibInt.intR.one) = _; lib_ring
  rw [h2, LibSum.sum_neg LibInt.intR, show pw (phiR n) (tt LibInt.intR n) 0 = (phiR n).one from rfl, trP_one n hn]
  show LibInt.intR.add (LibInt.intR.mul (coeff LibInt.intR n X 0) (Int.ofNat (n + 1))) _ = _
  rw [show Int.ofNat (n + 2) = LibInt.intR.add (Int.ofNat (n + 1)) LibInt.intR.one from rfl]
  generalize coeff LibInt.intR n X 0 = a; generalize Int.ofNat (n + 1) = c
  generalize sum (toSemi LibInt.intR) (fun j => coeff LibInt.intR n X (1 + j)) (rng n) = s
  show _ = LibInt.intR.add _ (LibInt.intR.neg (LibInt.intR.add a s))
  lib_ring

/-- **Tr((1 − ζ)A) ∈ ℓℤ.** -/
theorem tr_pi (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) (A : TP Int n) :
    ∃ c : Int, trP n ((phiR n).mul (LibNormOneMinus.oneSubT n) A) = LibInt.intR.mul c (Int.ofNat (n + 2)) := by
  obtain ⟨T, G, hpG⟩ := LibPhiDomain.ell_field n hn hl
  have he := LibPiPrime.pi_dvd_eps n hn G hpG _ ⟨A, rfl⟩
  rw [LibEpsHom.eps_val] at he
  obtain ⟨q, hq⟩ := LibIntDvdCast.castZ_zero_dvd G.K G.p1 G.hp G.hch G.one_ne _ he
  rw [hpG] at hq
  refine ⟨LibInt.intR.add (coeff LibInt.intR n ((phiR n).mul (LibNormOneMinus.oneSubT n) A) 0) (LibInt.intR.neg q), ?_⟩
  rw [tr_coord n hn hl, hq]
  generalize coeff LibInt.intR n ((phiR n).mul (LibNormOneMinus.oneSubT n) A) 0 = a; generalize Int.ofNat (n + 2) = l
  lib_ring

end LibTrPi

#print axioms LibTrPi.tr_coord
#print axioms LibTrPi.tr_pi
