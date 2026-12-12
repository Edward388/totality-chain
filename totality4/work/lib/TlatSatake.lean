/-
  lib/TlatSatake.lean — T46 shared library: Hecke eigenvalues of lattice functions at a prime p in Satake and SU(2)
  character form. Hypothesis hseq: λ_k f = χ_k f with χ_k = LibSU2Char.chi (λ_1) (p c) k (= LibTlatEuler.eigen_seq).
    seq_of_eigen      hseq from the hypotheses of eigen_seq (any T^b-invariant homogeneous eigenfunction)
    satake_hS         λ_1 = α + β, p c = αβ ⇒ λ_k f = h_k(α, β) f
    sym2_tr, sym3_tr, sym4_tr   tr A = λ_1, det A = p c ⇒ λ_(p²) f = tr Sym² A f, λ_(p³) f = tr Sym³ A f, λ_(p⁴) f = tr S⁴ A f
    cg_eigen          λ_j λ_(j+m) f = cgS (λ_1) (p c) j m f = Σ_{i≤j} (pc)^(j−i) λ_(m+2i) f (Clebsch–Gordan)
    cop_pow, eigen_coprime      p ∤ m ⇒ gcd(p^a, m) = 1, so λ_(p^a m) f = λ_(p^a) λ_m f
    seq_of_eigen_G0   hseq for Gamma_0(N)-invariant f
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatEuler
import lib.SU2Char
import lib.HeckeDiag
import lib.TlatG0

namespace LibTlatSatake
open DetChain LibRing LibSum LibSemi LibHeckeLattice LibHeckePPs LibPow2 LibSU2Char LibTlatEuler LibCRTList

variable {V : Type} (K : CRing V)

theorem seq_of_eigen (q : Nat) (hp : LibPrimePow.Prime (q + 2)) (e : Nat → Nat) (he : ∀ k, e k + 1 = (q + 2) ^ k)
    (f : V × V → V) (hfT : ∀ b ω, f (actC K (LibSL2Elem.e12 LibSL2Z.Z b) ω) = f ω)
    (c : V) (hc : ∀ ω, f (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (f ω))
    (lam : Nat → V) (hl : ∀ k ω, Tlat K (e k) f ω = K.mul (lam k) (f ω)) (ω : V × V) :
    ∀ k, K.mul (lam k) (f ω) = K.mul (chi K (lam 1) (pc K q c) k) (f ω) :=
  eigen_seq K q e f c lam hp he hfT hc hl ω

theorem seq_of_eigen_G0 (Nl q : Nat) (hp : LibPrimePow.Prime (q + 2)) (e : Nat → Nat) (he : ∀ k, e k + 1 = (q + 2) ^ k)
    (f : V × V → V) (hf : ∀ γ, LibGamma0.G0 LibSL2Z.Z (Nl : Int) γ → ∀ ω, f (actC K γ ω) = f ω)
    (c : V) (hc : ∀ ω, f (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (f ω))
    (lam : Nat → V) (hl : ∀ k ω, Tlat K (e k) f ω = K.mul (lam k) (f ω)) (ω : V × V) :
    ∀ k, K.mul (lam k) (f ω) = K.mul (chi K (lam 1) (pc K q c) k) (f ω) :=
  eigen_seq K q e f c lam hp he (fun b ω => hf _ (LibGamma0.g0_e12 LibSL2Z.Z (Nl : Int) b) ω) hc hl ω

section
variable (lam : Nat → V) (d F : V) (hseq : ∀ k, K.mul (lam k) F = K.mul (chi K (lam 1) d k) F)

/-- **Satake form**: λ_(p^k) = h_k(α, β). -/
theorem satake_hS (hseq : ∀ k, K.mul (lam k) F = K.mul (chi K (lam 1) d k) F) (α β : V)
    (h1 : lam 1 = K.add α β) (hd : d = K.mul α β) (k : Nat) :
    K.mul (lam k) F = K.mul (LibTridiagConst.hS K α β k) F := by
  rw [hseq k, h1, hd, ← (LibHeckeDiag.u_hS K α β k).1]; rfl

theorem sym2_tr (hseq : ∀ k, K.mul (lam k) F = K.mul (chi K (lam 1) d k) F) (A : Nat → Nat → V)
    (ht : K.add (A 0 0) (A 1 1) = lam 1) (hd : K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))) = d) :
    K.mul (lam 2) F = K.mul (LibMat.trace (toSemi K) 3 (LibSym2.s2 K A)) F := by
  rw [tr_s2_chi, ht, hd, hseq]

theorem sym3_tr (hseq : ∀ k, K.mul (lam k) F = K.mul (chi K (lam 1) d k) F) (A : Nat → Nat → V)
    (ht : K.add (A 0 0) (A 1 1) = lam 1) (hd : K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))) = d) :
    K.mul (lam 3) F = K.mul (LibMat.trace (toSemi K) 4 (LibSym3.s3 K A)) F := by
  rw [tr_s3_chi, ht, hd, hseq]

theorem sym4_tr (hseq : ∀ k, K.mul (lam k) F = K.mul (chi K (lam 1) d k) F) (A : Nat → Nat → V)
    (ht : K.add (A 0 0) (A 1 1) = lam 1) (hd : K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))) = d) :
    K.mul (lam 4) F = K.mul (LibMat.trace (toSemi K) 5 (LibSym22.S4 K A)) F := by
  rw [tr_S4_chi, ht, hd, hseq]

/-- **Clebsch–Gordan rule for Hecke eigenvalues.** -/
theorem cg_eigen (hseq : ∀ k, K.mul (lam k) F = K.mul (chi K (lam 1) d k) F) (j m : Nat) :
    K.mul (K.mul (lam j) (lam (j + m))) F = K.mul (cgS K (lam 1) d j m) F := by
  rw [← (cg_char K (lam 1) d j).1 m]
  calc K.mul (K.mul (lam j) (lam (j + m))) F = K.mul (lam j) (K.mul (lam (j + m)) F) := by lib_ring
    _ = K.mul (chi K (lam 1) d (j + m)) (K.mul (lam j) F) := by rw [hseq (j + m)]; lib_ring
    _ = _ := by rw [hseq j]; lib_ring
end

theorem cop_of_prime {p m : Nat} (hp : LibPrimePow.Prime p) (hm : ¬ p ∣ m) : cop p m := fun d h1 h2 => by
  cases hp.2 d h1 with
  | inl e => exact e
  | inr e => rw [e] at h2; exact absurd h2 hm

theorem cop_pow {p m : Nat} (h : cop m p) : ∀ a, cop m (p ^ a)
  | 0 => fun d _ h2 => LibGcd.dvd_one' h2
  | a + 1 => by rw [Nat.pow_succ]; exact cop_mul (cop_pow h a) h

/-- **Coprime splitting of eigenvalues** at p^a · m. -/
theorem eigen_coprime (q a m' N' : Nat) (hp : LibPrimePow.Prime (q + 2)) (hm : ¬ (q + 2) ∣ m' + 1)
    (pa' : Nat) (hpa : pa' + 1 = (q + 2) ^ a) (hN : (pa' + 1) * (m' + 1) = N' + 1)
    (f : V × V → V) (hf : ∀ γ, LibHamSplit.det2 LibSL2Z.Z γ = LibSL2Z.Z.one → ∀ ω, f (actC K γ ω) = f ω)
    (la lm lN : V) (h1 : ∀ w, Tlat K pa' f w = K.mul la (f w)) (h2 : ∀ w, Tlat K m' f w = K.mul lm (f w))
    (h3 : ∀ w, Tlat K N' f w = K.mul lN (f w)) (ω : V × V) :
    K.mul lN (f ω) = K.mul (K.mul la lm) (f ω) := by
  have hc : cop (pa' + 1) (m' + 1) := by
    rw [hpa]
    exact LibCopDiv.cop_symm (cop_pow (LibCopDiv.cop_symm (cop_of_prime hp hm)) a)
  exact LibTlatLin.eigen_mul K pa' m' N' hN hc f hf la lm lN h1 h2 h3 ω
end LibTlatSatake

#print axioms LibTlatSatake.seq_of_eigen
#print axioms LibTlatSatake.seq_of_eigen_G0
#print axioms LibTlatSatake.satake_hS
#print axioms LibTlatSatake.sym2_tr
#print axioms LibTlatSatake.sym3_tr
#print axioms LibTlatSatake.sym4_tr
#print axioms LibTlatSatake.cg_eigen
#print axioms LibTlatSatake.cop_of_prime
#print axioms LibTlatSatake.cop_pow
#print axioms LibTlatSatake.eigen_coprime
