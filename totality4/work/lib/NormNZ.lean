/-
  lib/NormNZ.lean — T46 shared library (G1647): a nonzero element of ℤ[ζ_ℓ] has nonzero norm, and the norm is
  multiplicative-cancellative (ℓ = n + 2 prime, n ≥ 1).

    sig_ne        A ≠ 0 ⇒ σ_a(A) ≠ 0
    one_ne        1 ≠ 0 in ℤ[ζ_ℓ]
    pF_ne         nonzero factors ⇒ nonzero product (integral domain)
    norm_ne       A ≠ 0 ⇒ N(A) ≠ 0
    mul_cancel    A ≠ 0, AX = AY ⇒ X = Y
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConjProd
import lib.PhiDomain
import lib.NormGal

namespace LibNormNZ
open DetChain LibRing LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibSigmaPhi LibNormPhi LibVandEval

variable (n : Nat)

theorem sig_ne (hn : 1 ≤ n) (a b q : Nat) (hab : a * b = 1 + q * (n + 2)) (A : TP Int n) (hA : A ≠ (phiR n).zero) :
    sig n a A ≠ (phiR n).zero := fun h => by
  have hb : b * a = 1 + q * (n + 2) := (Nat.mul_comm b a).trans hab
  apply hA
  rw [← LibNormGal.sig_inv n hn a b q hab A, h]
  exact (sig_hom n hn b a q hb).1

theorem one_ne (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) : (phiR n).one ≠ (phiR n).zero := fun h => by
  obtain ⟨T, G, hpG⟩ := LibPhiDomain.ell_field n hn hl
  have hh := LibEpsHom.eps_hom G.K n (hpG ▸ G.hch)
  apply G.one_ne
  rw [← hh.2.1, ← hh.1, h]

theorem pF_ne (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) : ∀ k (c : Nat → TP Int n),
    (∀ j, j < k → c j ≠ (phiR n).zero) → pF (phiR n) c k ≠ (phiR n).zero
  | 0, _, _ => one_ne n hn hl
  | k + 1, c, h => fun hz => by
    have h0 := h 0 (Nat.succ_pos k)
    have hr := pF_ne hn hl k (fun i => c (i + 1)) (fun j hj => h (j + 1) (Nat.succ_lt_succ hj))
    exact hr (LibPhiDomain.phi_domain n hn hl _ _ hz h0)

/-- **A ≠ 0 ⇒ N(A) ≠ 0.** -/
theorem norm_ne (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) (A : TP Int n) (hA : A ≠ (phiR n).zero) : nP n A ≠ 0 := fun h => by
  have hc := LibConjProd.conj_prod n hn hl A
  rw [h, show mono LibInt.intR n 0 (0 : Int) = (phiR n).zero from LibASFrob.mono0_zeroQ LibInt.intR n (phig n) (phig_supp n)] at hc
  refine pF_ne n hn hl (n + 1) _ (fun j hj => ?_) hc
  obtain ⟨b, q, hab⟩ := LibConjProd.inv_ell n hl (j + 1) (Nat.succ_pos j) (Nat.succ_lt_succ hj)
  exact sig_ne n hn (j + 1) b q hab A hA

/-- **Cancellation.** -/
theorem mul_cancel (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) (A X Y : TP Int n) (hA : A ≠ (phiR n).zero)
    (h : (phiR n).mul A X = (phiR n).mul A Y) : X = Y := by
  have hz : (phiR n).mul A ((phiR n).add X ((phiR n).neg Y)) = (phiR n).zero := by
    have e : (phiR n).mul A ((phiR n).add X ((phiR n).neg Y)) = (phiR n).add ((phiR n).mul A X) ((phiR n).neg ((phiR n).mul A Y)) := by
      lib_ring
    rw [e, h]; lib_ring
  have hd := LibPhiDomain.phi_domain n hn hl A _ hz hA
  have e : X = (phiR n).add ((phiR n).add X ((phiR n).neg Y)) Y := by lib_ring
  rw [e, hd]; lib_ring

end LibNormNZ

#print axioms LibNormNZ.sig_ne
#print axioms LibNormNZ.one_ne
#print axioms LibNormNZ.pF_ne
#print axioms LibNormNZ.norm_ne
#print axioms LibNormNZ.mul_cancel
