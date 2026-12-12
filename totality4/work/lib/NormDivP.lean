/-
  lib/NormDivP.lean — T46 shared library (G1626): a ring map that kills A kills its norm.

    red_norm      ρ : R[x]/(G) → S ring map, ρ(A) = 0 ⇒ ρ(N(A)) = 0   (N(A) = A·adjB A)
    evS_const     evaluation of a constant polynomial
    evq_mono      evq (c) = φ(c)
    evq_norm      G^φ(z) = 0, evq A = 0 ⇒ φ(N(A)) = 0
    redP_norm     ℤ[ζ_ℓ] → K (t ↦ ζ), red A = 0 ⇒ castZ N(A) = 0
    redP_norm_ff  the same for the residue fields of LibPhiRed.redP_ex (characteristic p)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormAdj
import lib.NormPhi
import lib.QuotEval

namespace LibNormDivP
open DetChain LibRing LibNewton LibCvAlg LibTPoly LibKumRing LibKumFrob LibMonicQuot LibQMono LibSum LibSemi LibMat LibDet
  LibLegSum LibQNorm LibNormAdj LibQuotEval LibHeckeHom

section Gen
variable {R S : Type} (K : CRing R) (L : CRing S) (N : Nat) (g : Nat → R) (hg : Supp K g (N + 1))

/-- **A ring map that kills A kills its norm.** -/
theorem red_norm (hN : 1 ≤ N) (ρ : TP R N → S) (hρ : IsHom (qR K N g hg) L ρ) (A : TP R N) (hA : ρ A = L.zero) :
    ρ (mono K N 0 (normQ K N g hg A)) = L.zero := by
  rw [← adj_mul K N g hg hN A, hρ.2.2.2, hA]
  generalize ρ (adjB K N g hg A) = u; lib_ring

variable (φ : R → S) (hφ : IsHom K L φ) (z : S)

include hφ in
theorem evS_const (f : Nat → R) (hf : ∀ i, f (i + 1) = K.zero) : ∀ k, evS L φ z f (k + 1) = φ (f 0)
  | 0 => by
    show L.add L.zero (L.mul (φ (f 0)) L.one) = φ (f 0)
    generalize φ (f 0) = a; lib_ring
  | k + 1 => by
    show L.add (evS L φ z f (k + 1)) (L.mul (φ (f (k + 1))) (pw L z (k + 1))) = φ (f 0)
    rw [evS_const f hf k, hf k, hφ.1]
    generalize φ (f 0) = a; generalize pw L z (k + 1) = b; lib_ring

include hφ in
/-- **evq (c) = φ(c).** -/
theorem evq_mono (c : R) : evq K L φ z N (mono K N 0 c) = φ c := by
  show evS L φ z (coeff K N (mono K N 0 c)) (N + 1) = φ c
  rw [evS_ext L φ z _ (fun i => K.mul c (idM K i 0)) (fun i => by
      rw [coeff_mono K c (Nat.zero_le N) i, shN_dl1 K 0 i c, shN_dl_ind K i 0]) (N + 1),
    evS_const K L φ hφ z _ (fun i => show K.mul c K.zero = K.zero by lib_ring) N]
  show φ (K.mul c K.one) = φ c
  rw [show K.mul c K.one = c by lib_ring]

include hφ in
/-- **Evaluation: evq A = 0 ⇒ φ(N(A)) = 0.** -/
theorem evq_norm (hN : 1 ≤ N) (hz : L.add (evS L φ z g (N + 1)) (pw L z (N + 1)) = L.zero) (A : TP R N)
    (hA : evq K L φ z N A = L.zero) : φ (normQ K N g hg A) = L.zero := by
  rw [← evq_mono K L N φ hφ z]
  exact red_norm K L N g hg hN _ (evq_hom K L φ hφ z N g hg hz) A hA

end Gen

section Phi
variable {R : Type} (K : CRing R)

/-- **ℤ[ζ_ℓ]: red A = 0 ⇒ castZ N(A) = 0.** -/
theorem redP_norm (hK : NoZD K) (n : Nat) (hn : 1 ≤ n) (ζ : R) (hζ : pw K ζ (n + 2) = K.one) (h1 : ζ ≠ K.one)
    (A : TP Int n) (hA : LibPhiRed.redP K n ζ A = K.zero) : castZ K (LibNormPhi.nP n A) = K.zero := by
  have e := red_norm LibInt.intR K n (LibPhiRed.phig n) (LibPhiRed.phig_supp n) hn _
    (LibPhiRed.redP_hom K hK n ζ hζ h1) A hA
  exact (evq_mono LibInt.intR K n (castZ K) (castZ_hom K) ζ (LibNormPhi.nP n A)).symm.trans e

end Phi

/-- **Residue fields of characteristic p.** For p odd, ℓ = n + 2 prime ≠ p, there is a finite field of characteristic p
  and a reduction ℤ[ζ_ℓ] → F such that every A killed by it has castZ N(A) = 0 in F. -/
theorem redP_norm_ff (m : Nat) (hp : LibZp.Prime1 (LibEulerCrit.k m)) (n : Nat) (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2))
    (hne : n + 2 ≠ LibEulerCrit.k m + 1) :
    ∃ T : Type, ∃ G : LibKumTower.FFData T, G.p1 = LibEulerCrit.k m ∧ ∃ ζ : T, pw G.K ζ (n + 2) = G.K.one ∧
      IsHom (LibPhiRed.phiR n) G.K (LibPhiRed.redP G.K n ζ) ∧
      ∀ A : TP Int n, LibPhiRed.redP G.K n ζ A = G.K.zero → castZ G.K (LibNormPhi.nP n A) = G.K.zero := by
  obtain ⟨T, G, hpG, ζ, h1, _, hh⟩ := LibPhiRed.redP_ex m hp n hl hne
  refine ⟨T, G, hpG, ζ, h1, hh, fun A hA => ?_⟩
  have e := red_norm LibInt.intR G.K n (LibPhiRed.phig n) (LibPhiRed.phig_supp n) hn _ hh A hA
  exact (evq_mono LibInt.intR G.K n (castZ G.K) (castZ_hom G.K) ζ (LibNormPhi.nP n A)).symm.trans e

end LibNormDivP

#print axioms LibNormDivP.red_norm
#print axioms LibNormDivP.evS_const
#print axioms LibNormDivP.evq_mono
#print axioms LibNormDivP.evq_norm
#print axioms LibNormDivP.redP_norm
#print axioms LibNormDivP.redP_norm_ff
