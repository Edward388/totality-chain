/-
  lib/TraceGal.lean — T46 shared library (G1643b): Tr(σ_a A) = Tr(A) in ℤ[ζ_ℓ] (ℓ = n + 2 prime, n ≥ 1, a·b = 1 + q·ℓ).
  Method: linearity, A = Σ_k c_k ζ^k, and Tr(ζ^(ak)) = Tr(ζ^k) (both −1 for 1 ≤ k ≤ ℓ − 2, since ℓ ∤ ak).

    castZ_int       castZ on ℤ is the identity
    castZ_phi       castZ c = c (the constant) in ℤ[ζ_ℓ]
    tr_zero, tr_qsum   Tr(0) = 0, Tr(Σ) = Σ Tr
    not_dvd_ak      1 ≤ k ≤ ℓ − 1 ⇒ ak = Qℓ + R with 0 < R < ℓ
    trace_gal       Tr(σ_a A) = Tr(A)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SigmaPhi
import lib.DivRem

namespace LibTraceGal
open DetChain LibRing LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibQuotEval LibHeckeHom LibSum LibSemi LibTracePhi
  LibSigmaPhi LibTraceQ

theorem castZ_int : ∀ c : Int, castZ LibInt.intR c = c
  | .ofNat m => castN_int m
  | .negSucc m => by
    show LibInt.intR.neg (castN LibInt.intR (m + 1)) = Int.negSucc m
    rw [castN_int]; rfl

theorem castZ_phi (n : Nat) (c : Int) : castZ (phiR n) c = mono LibInt.intR n 0 c := by
  have h := LibFrobCyc.hom_castZ LibInt.intR (phiR n) (fun a => mono LibInt.intR n 0 a)
    (LibNormHom.c0_hom LibInt.intR n (phig n) (phig_supp n)) c
  rw [castZ_int] at h
  exact h.symm

theorem tr_zero (n : Nat) : trP n (phiR n).zero = 0 := by
  have h := trP_add n (phiR n).zero (phiR n).zero
  rw [show (phiR n).add (phiR n).zero (phiR n).zero = (phiR n).zero by lib_ring] at h
  have e : trP n (phiR n).zero = LibInt.intR.add (LibInt.intR.add (trP n (phiR n).zero) (trP n (phiR n).zero))
      (LibInt.intR.neg (trP n (phiR n).zero)) := by generalize trP n (phiR n).zero = u; lib_ring
  rw [e, ← h]; generalize trP n (phiR n).zero = u; show LibInt.intR.add u (LibInt.intR.neg u) = LibInt.intR.zero; lib_ring

theorem tr_qsum (n : Nat) {A : Type} (f : A → TP Int n) : ∀ l : List A,
    trP n (sum (toSemi (phiR n)) f l) = sum (toSemi LibInt.intR) (fun x => trP n (f x)) l
  | [] => tr_zero n
  | x :: l => by
    show trP n ((phiR n).add (f x) (sum (toSemi (phiR n)) f l)) = LibInt.intR.add (trP n (f x)) _
    rw [trP_add, tr_qsum n f l]

theorem not_dvd_ak (n a b q k : Nat) (hab : a * b = 1 + q * (n + 2)) (hk0 : 0 < k) (hk : k < n + 2) :
    ∃ Q R, a * k = Q * (n + 2) + R ∧ 0 < R ∧ R < n + 2 := by
  obtain ⟨Q, R, hQ, hR⟩ := LibDivRem.rem_exists (Nat.succ_pos (n + 1)) (a * k)
  refine ⟨Q, R, hQ, ?_, hR⟩
  cases R with
  | succ r => exact Nat.succ_pos r
  | zero =>
    exfalso
    have e1 : a * k * b = (k * q) * (n + 2) + k := by
      rw [show a * k * b = k * (a * b) by lib_nat, hab]; lib_nat
    have e2 : a * k * b = (Q * b) * (n + 2) + 0 := by
      rw [hQ]; lib_nat
    have := (LibDivRem.uniq_rem hk (Nat.succ_pos (n + 1)) (e1.symm.trans e2)).1
    rw [this] at hk0; exact Nat.lt_irrefl 0 hk0

theorem tr_pow_eq (n : Nat) (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) (a b q : Nat) (hab : a * b = 1 + q * (n + 2))
    (k : Nat) (hk : k < n + 1) :
    trP n (pw (phiR n) (pw (phiR n) (tt LibInt.intR n) a) k) = trP n (pw (phiR n) (tt LibInt.intR n) k) := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [← LibEuler.pw_mul_r]
    obtain ⟨Q, R, hQ, hR0, hR⟩ := not_dvd_ak n a b q (k + 1) hab (Nat.succ_pos k) (Nat.lt_trans hk (Nat.lt_succ_self _))
    rw [LibTracePow.trP_tpow n hn hl _ Q R hQ hR0 hR,
      LibTracePow.trP_tpow n hn hl (k + 1) 0 (k + 1) (by rw [Nat.zero_mul, Nat.zero_add]) (Nat.succ_pos k)
        (Nat.lt_trans hk (Nat.lt_succ_self _))]

/-- **Tr(σ_a A) = Tr(A).** -/
theorem trace_gal (n : Nat) (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) (a b q : Nat) (hab : a * b = 1 + q * (n + 2))
    (A : TP Int n) : trP n (sig n a A) = trP n A := by
  have hd := LibQNorm.decomp_sum LibInt.intR n (phig n) (phig_supp n) hn A
  have hs := sig_hom n hn a b q hab
  have e1 : sig n a A = sum (toSemi (phiR n)) (fun k => (phiR n).mul (mono LibInt.intR n 0 (coeff LibInt.intR n A k))
      (pw (phiR n) (pw (phiR n) (tt LibInt.intR n) a) k)) (rng (n + 1)) := by
    refine (congrArg (sig n a) hd).trans ((LibNormHom.hom_sum (phiR n) (phiR n) (sig n a) hs _ _).trans ?_)
    apply sum_ext (toSemi (phiR n)); intro k
    show sig n a ((phiR n).mul (mono LibInt.intR n 0 (coeff LibInt.intR n A k)) (pw (phiR n) (tt LibInt.intR n) k)) = _
    rw [hs.2.2.2, sig_c, castZ_phi, LibFrobCyc.hom_pw (phiR n) (phiR n) _ hs, sig_t n hn a]
  rw [e1, tr_qsum]
  refine Eq.trans ?_ ((congrArg (trP n) hd).trans (tr_qsum n (fun k => (phiR n).mul (mono LibInt.intR n 0 (coeff LibInt.intR n A k))
    (pw (phiR n) (tt LibInt.intR n) k)) (rng (n + 1)))).symm
  apply sum_ext_mem (toSemi LibInt.intR); intro k hk
  show trP n ((phiR n).mul _ _) = trP n ((phiR n).mul _ _)
  rw [trP_cmul, trP_cmul, tr_pow_eq n hn hl a b q hab k (LibBinom.mem_rng hk)]

end LibTraceGal

#print axioms LibTraceGal.castZ_int
#print axioms LibTraceGal.castZ_phi
#print axioms LibTraceGal.tr_zero
#print axioms LibTraceGal.tr_qsum
#print axioms LibTraceGal.not_dvd_ak
#print axioms LibTraceGal.tr_pow_eq
#print axioms LibTraceGal.trace_gal
