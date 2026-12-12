/-
  lib/NormModEll.lean — T46 shared library (G1661, G1662): the augmentation is Galois invariant, and the norm of
  ℤ[ζ_ℓ] is congruent to the (ℓ − 1)-th power of the coordinate sum modulo ℓ (ℓ = n + 2 prime, n ≥ 1).

    hom_ext       ring maps ℤ[ζ_ℓ] → K agreeing on constants and on ζ agree
    eps_sig       ε ∘ σ_a = ε
    pF_const      Π_{j<k} x = x^k
    eps_norm      ε(N(A)) = ε(A)^(ℓ−1)
    norm_mod_ell  N(A) − (Σ a_i)^(ℓ−1) ∈ ℓℤ
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConjProd
import lib.EpsHom
import lib.PhiDomain

namespace LibNormModEll
open DetChain LibRing LibSum LibSemi LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibSigmaPhi LibNormPhi LibHeckeHom LibVandEval

variable (n : Nat)

theorem hom_ext (hn : 1 ≤ n) {R : Type} (K : CRing R) (φ ψ : TP Int n → R) (hφ : IsHom (phiR n) K φ) (hψ : IsHom (phiR n) K ψ)
    (hc : ∀ c, φ (mono LibInt.intR n 0 c) = ψ (mono LibInt.intR n 0 c)) (ht : φ (tt LibInt.intR n) = ψ (tt LibInt.intR n))
    (A : TP Int n) : φ A = ψ A := by
  have hd : A = sum (toSemi (phiR n)) (fun k => (phiR n).mul (mono LibInt.intR n 0 (coeff LibInt.intR n A k))
      (pw (phiR n) (tt LibInt.intR n) k)) (rng (n + 1)) := LibQNorm.decomp_sum LibInt.intR n (phig n) (phig_supp n) hn A
  rw [hd, LibNormHom.hom_sum (phiR n) K φ hφ, LibNormHom.hom_sum (phiR n) K ψ hψ]
  apply sum_ext (toSemi K); intro k
  show φ ((phiR n).mul _ (pw (phiR n) (tt LibInt.intR n) k)) = ψ ((phiR n).mul _ (pw (phiR n) (tt LibInt.intR n) k))
  rw [hφ.2.2.2, hψ.2.2.2, LibFrobCyc.hom_pw (phiR n) K _ hφ, LibFrobCyc.hom_pw (phiR n) K _ hψ, hc, ht]

/-- **ε ∘ σ_a = ε.** -/
theorem eps_sig (hn : 1 ≤ n) {T : Type} (G : LibKumTower.FFData T) (hpG : G.p1 + 1 = n + 2) (a b q : Nat)
    (hab : a * b = 1 + q * (n + 2)) (A : TP Int n) : LibEpsHom.eps G.K n (sig n a A) = LibEpsHom.eps G.K n A := by
  have hh := LibEpsHom.eps_hom G.K n (hpG ▸ G.hch)
  have hs := sig_hom n hn a b q hab
  have hcomp : IsHom (phiR n) G.K (fun X => LibEpsHom.eps G.K n (sig n a X)) :=
    ⟨by show LibEpsHom.eps G.K n (sig n a (phiR n).zero) = _; rw [hs.1, hh.1],
     by show LibEpsHom.eps G.K n (sig n a (phiR n).one) = _; rw [hs.2.1, hh.2.1],
     fun x y => by show LibEpsHom.eps G.K n (sig n a ((phiR n).add x y)) = _; rw [hs.2.2.1, hh.2.2.1],
     fun x y => by show LibEpsHom.eps G.K n (sig n a ((phiR n).mul x y)) = _; rw [hs.2.2.2, hh.2.2.2]⟩
  refine hom_ext n hn G.K _ _ hcomp hh (fun c => ?_) ?_ A
  · show LibEpsHom.eps G.K n (sig n a (mono LibInt.intR n 0 c)) = _
    rw [sig_c, LibTraceGal.castZ_phi]
  · show LibEpsHom.eps G.K n (sig n a (tt LibInt.intR n)) = _
    rw [sig_t n hn a, LibFrobCyc.hom_pw (phiR n) G.K _ hh]
    show pw G.K (LibQuotEval.evq LibInt.intR G.K (castZ G.K) G.K.one n (tt LibInt.intR n)) a
      = LibQuotEval.evq LibInt.intR G.K (castZ G.K) G.K.one n (tt LibInt.intR n)
    rw [LibVandEval.evq_t LibInt.intR G.K (castZ G.K) (castZ_hom G.K) n hn, LibFermat.pw_one]

theorem pF_const {R : Type} (K : CRing R) (x : R) : ∀ k, pF K (fun _ => x) k = pw K x k
  | 0 => rfl
  | k + 1 => by
    show K.mul x (pF K (fun _ => x) k) = K.mul (pw K x k) x
    rw [pF_const K x k]; generalize pw K x k = u; lib_ring

theorem eps_norm (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) {T : Type} (G : LibKumTower.FFData T) (hpG : G.p1 + 1 = n + 2)
    (A : TP Int n) : castZ G.K (nP n A) = pw G.K (LibEpsHom.eps G.K n A) (n + 1) := by
  have hh := LibEpsHom.eps_hom G.K n (hpG ▸ G.hch)
  have hc := congrArg (LibEpsHom.eps G.K n) (LibConjProd.conj_prod n hn hl A)
  rw [LibConjProd.cprod, LibConjProd.hom_pF (phiR n) G.K _ hh] at hc
  have e2 : LibEpsHom.eps G.K n (mono LibInt.intR n 0 (nP n A)) = castZ G.K (nP n A) :=
    LibNormDivP.evq_mono LibInt.intR G.K n (castZ G.K) (castZ_hom G.K) _ (nP n A)
  rw [← e2, ← hc, ← pF_const G.K]
  refine LibConjProd.pF_ext G.K (n + 1) _ _ (fun j hj => ?_)
  obtain ⟨b, q, hab⟩ := LibConjProd.inv_ell n hl (j + 1) (Nat.succ_pos j) (Nat.succ_lt_succ hj)
  exact eps_sig n hn G hpG (j + 1) b q hab A

/-- **N(A) ≡ (Σ a_i)^(ℓ−1) (mod ℓ).** -/
theorem norm_mod_ell (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) (A : TP Int n) :
    ∃ q : Int, LibInt.intR.add (nP n A) (LibInt.intR.neg (pw LibInt.intR (sum (toSemi LibInt.intR) (coeff LibInt.intR n A) (rng (n + 1))) (n + 1)))
      = LibInt.intR.mul q (Int.ofNat (n + 2)) := by
  obtain ⟨T, G, hpG⟩ := LibPhiDomain.ell_field n hn hl
  have hz := LibHeckeHom.castZ_hom G.K
  have e := eps_norm n hn hl G hpG A
  rw [LibEpsHom.eps_val, ← LibFrobCyc.hom_pw LibInt.intR G.K _ hz] at e
  obtain ⟨c, hc⟩ := LibIntDvdCast.castZ_zero_dvd G.K G.p1 G.hp G.hch G.one_ne
    (LibInt.intR.add (nP n A) (LibInt.intR.neg (pw LibInt.intR (sum (toSemi LibInt.intR) (coeff LibInt.intR n A) (rng (n + 1))) (n + 1)))) (by
    rw [hz.2.2.1, LibFrobCyc.hom_neg LibInt.intR G.K _ hz, e]; lib_ring)
  rw [hpG] at hc
  exact ⟨c, hc⟩

end LibNormModEll

#print axioms LibNormModEll.hom_ext
#print axioms LibNormModEll.eps_sig
#print axioms LibNormModEll.pF_const
#print axioms LibNormModEll.eps_norm
#print axioms LibNormModEll.norm_mod_ell
