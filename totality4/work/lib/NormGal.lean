/-
  lib/NormGal.lean — T46 shared library (G1643c): N(σ_a A) = N(A) in ℤ[ζ_ℓ] (ℓ = n + 2, n ≥ 1, a·b = 1 + q·ℓ).
  Method: matrix similarity. P_ψ(i, k) = (ψ(ζ^k))_i for a ring endomorphism ψ fixing constants; then
  (ψX)_i = Σ_k P(i,k) X_k, P·M_A = M_{ψA}·P, and σ_b ∘ σ_a = id gives P_b·P_a = I, so det P_a is a unit.

    PM, coeff_psi   coordinates of ψ(X)
    sim             P·M_A = M_{ψA}·P
    sig_inv         σ_b(σ_a A) = A
    norm_gal        N(σ_a A) = N(A)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TraceGal

namespace LibNormGal
open DetChain LibRing LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibQuotEval LibHeckeHom LibSum LibSemi LibMat LibDet
  LibSigmaPhi LibQNorm LibNormPhi LibTraceGal

variable (n : Nat)

/-- the matrix of ψ -/
def PM (ψ : TP Int n → TP Int n) (i k : Nat) : Int := coeff LibInt.intR n (ψ (pw (phiR n) (tt LibInt.intR n) k)) i

theorem coeff_psi (hn : 1 ≤ n) (ψ : TP Int n → TP Int n) (hψ : IsHom (phiR n) (phiR n) ψ)
    (hc : ∀ c, ψ (mono LibInt.intR n 0 c) = mono LibInt.intR n 0 c) (X : TP Int n) (i : Nat) (hi : i ≤ n) :
    coeff LibInt.intR n (ψ X) i = sum (toSemi LibInt.intR) (fun k => LibInt.intR.mul (PM n ψ i k) (coeff LibInt.intR n X k)) (rng (n + 1)) := by
  have hd := decomp_sum LibInt.intR n (phig n) (phig_supp n) hn X
  have e1 : ψ X = sum (toSemi (phiR n)) (fun k => (phiR n).mul (mono LibInt.intR n 0 (coeff LibInt.intR n X k))
      (ψ (pw (phiR n) (tt LibInt.intR n) k))) (rng (n + 1)) := by
    refine (congrArg ψ hd).trans ((LibNormHom.hom_sum (phiR n) (phiR n) ψ hψ _ _).trans ?_)
    apply sum_ext (toSemi (phiR n)); intro k
    show ψ ((phiR n).mul (mono LibInt.intR n 0 (coeff LibInt.intR n X k)) (pw (phiR n) (tt LibInt.intR n) k)) = _
    rw [hψ.2.2.2, hc]
  rw [e1]
  refine (coeff_qsum LibInt.intR n (phig n) (phig_supp n) _ i hi _).trans ?_
  apply sum_ext (toSemi LibInt.intR); intro k
  show coeff LibInt.intR n ((phiR n).mul (mono LibInt.intR n 0 (coeff LibInt.intR n X k)) (ψ (pw (phiR n) (tt LibInt.intR n) k))) i = _
  exact (coeff_cmul LibInt.intR n (phig n) (phig_supp n) _ _ i).trans (LibInt.intR.mul_comm _ _)

theorem sim (hn : 1 ≤ n) (ψ : TP Int n → TP Int n) (hψ : IsHom (phiR n) (phiR n) ψ)
    (hc : ∀ c, ψ (mono LibInt.intR n 0 c) = mono LibInt.intR n 0 c) (A : TP Int n) (i m : Nat) (hi : i ≤ n) :
    mmul (toSemi LibInt.intR) (n + 1) (PM n ψ) (MA LibInt.intR n (phig n) (phig_supp n) A) i m
      = mmul (toSemi LibInt.intR) (n + 1) (MA LibInt.intR n (phig n) (phig_supp n) (ψ A)) (PM n ψ) i m := by
  have e1 := coeff_psi n hn ψ hψ hc ((phiR n).mul A (pw (phiR n) (tt LibInt.intR n) m)) i hi
  rw [hψ.2.2.2] at e1
  have e2 := lin LibInt.intR n (phig n) (phig_supp n) hn (ψ A) (ψ (pw (phiR n) (tt LibInt.intR n) m)) i hi
  exact e1.symm.trans e2

theorem sig_inv (hn : 1 ≤ n) (a b q : Nat) (hab : a * b = 1 + q * (n + 2)) (A : TP Int n) : sig n b (sig n a A) = A := by
  have hba : b * a = 1 + q * (n + 2) := by rw [Nat.mul_comm]; exact hab
  have hid : IsHom (phiR n) (phiR n) (fun x => x) := ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  refine LibFrobCyc.hom_ext LibInt.intR (phiR n) n (phig n) (phig_supp n) hn (fun x => sig n b (sig n a x)) (fun x => x)
    (LibFrobCyc.hom_comp (phiR n) (phiR n) (phiR n) _ _ (sig_hom n hn a b q hab) (sig_hom n hn b a q hba)) hid
    (fun c => ?_) ?_ A
  · show sig n b (sig n a (mono LibInt.intR n 0 c)) = mono LibInt.intR n 0 c
    rw [sig_c, castZ_phi, sig_c, castZ_phi]
  · show sig n b (sig n a (tt LibInt.intR n)) = tt LibInt.intR n
    rw [sig_t n hn a, LibFrobCyc.hom_pw (phiR n) (phiR n) _ (sig_hom n hn b a q hba), sig_t n hn b, ← LibEuler.pw_mul_r,
      Nat.mul_comm, hab, LibEuler.pw_add_r, Nat.mul_comm q, LibEuler.pw_mul_r, LibPhiProj.t_pow_phi n hn, LibFermat.pw_one]
    show (phiR n).mul ((phiR n).mul (phiR n).one (tt LibInt.intR n)) (phiR n).one = tt LibInt.intR n
    generalize tt LibInt.intR n = u; lib_ring

theorem sig_c' (a : Nat) (c : Int) : sig n a (mono LibInt.intR n 0 c) = mono LibInt.intR n 0 c := by
  rw [sig_c, castZ_phi]

theorem P_inv (hn : 1 ≤ n) (a b q : Nat) (hab : a * b = 1 + q * (n + 2)) (i m : Nat) (hi : i ≤ n) (hm : m ≤ n) :
    mmul (toSemi LibInt.intR) (n + 1) (PM n (sig n b)) (PM n (sig n a)) i m = idM LibInt.intR i m := by
  have hba : b * a = 1 + q * (n + 2) := by rw [Nat.mul_comm]; exact hab
  have e := coeff_psi n hn (sig n b) (sig_hom n hn b a q hba) (sig_c' n b) (sig n a (pw (phiR n) (tt LibInt.intR n) m)) i hi
  have ht : pw (phiR n) (tt LibInt.intR n) m = mono LibInt.intR n m 1 := LibQMono.tpowQ LibInt.intR n (phig n) (phig_supp n) hn m hm
  have hl : coeff LibInt.intR n (pw (phiR n) (tt LibInt.intR n) m) i = idM LibInt.intR i m := by
    rw [ht, coeff_mono LibInt.intR (1 : Int) hm]; exact shN_dl_ind LibInt.intR i m
  rw [sig_inv n hn a b q hab] at e
  exact e.symm.trans hl

/-- **N(σ_a A) = N(A).** -/
theorem norm_gal (hn : 1 ≤ n) (a b q : Nat) (hab : a * b = 1 + q * (n + 2)) (A : TP Int n) : nP n (sig n a A) = nP n A := by
  have hsa := sig_hom n hn a b q hab
  have hdet : LibInt.intR.mul (det LibInt.intR (n + 1) (PM n (sig n b))) (det LibInt.intR (n + 1) (PM n (sig n a))) = 1 := by
    rw [← LibDetMul.det_mul LibInt.intR (n + 1),
      det_ext LibInt.intR (n + 1) _ (idM LibInt.intR) (fun i m hi hm =>
        P_inv n hn a b q hab i m (Nat.le_of_lt_succ hi) (Nat.le_of_lt_succ hm)), det_ident]
    rfl
  have hne : det LibInt.intR (n + 1) (PM n (sig n a)) ≠ LibInt.intR.zero := fun e => by
    rw [e] at hdet
    exact absurd (hdet.symm.trans (by generalize det LibInt.intR (n + 1) (PM n (sig n b)) = u; show LibInt.intR.mul u LibInt.intR.zero = LibInt.intR.zero; lib_ring)) (by decide)
  have hs : LibInt.intR.mul (det LibInt.intR (n + 1) (PM n (sig n a))) (nP n A)
      = LibInt.intR.mul (nP n (sig n a A)) (det LibInt.intR (n + 1) (PM n (sig n a))) := by
    show LibInt.intR.mul _ (det LibInt.intR (n + 1) (MA LibInt.intR n (phig n) (phig_supp n) A))
      = LibInt.intR.mul (det LibInt.intR (n + 1) (MA LibInt.intR n (phig n) (phig_supp n) (sig n a A))) _
    rw [← LibDetMul.det_mul LibInt.intR (n + 1), ← LibDetMul.det_mul LibInt.intR (n + 1)]
    exact det_ext LibInt.intR (n + 1) _ _ (fun i m hi _ => sim n hn (sig n a) hsa (sig_c' n a) A i m (Nat.le_of_lt_succ hi))
  exact (LibNormProd.cancel_l LibInt.intR LibInt.int_noZD _ _ _ hne hs).symm

end LibNormGal

#print axioms LibNormGal.coeff_psi
#print axioms LibNormGal.sim
#print axioms LibNormGal.sig_inv
#print axioms LibNormGal.P_inv
#print axioms LibNormGal.norm_gal

#print axioms LibNormGal.sig_c'
