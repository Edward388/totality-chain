/-
  lib/TlatUpSatake.lean — T46 shared library: the sequence t of lib/TlatUpClosed is the Satake / SU(2)-character
  sequence χ of lib/SU2Char, and U_{p^k} on g written through the T_{p^k}-eigenvalues λ_k of g.
    tseq_chi        t_{k+1} = χ_k and t_k = (uw k).2
    castZ_mul_pc    castZ(q + 2) · c = pc q c   (c added q + 2 times, lib/TlatEuler.pc)
    up_satake       T_{p^k} g = λ_k g for all k ⇒ U_{p^(k+1)} g = λ_{k+1} g − λ_k B_p g
    chi_vieta       (α − β) χ_k(α + β, αβ) = α^(k+1) − β^(k+1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatUpClosed
import lib.TlatSatake

namespace LibTlatUpSatake
open DetChain LibRing LibHamSplit LibSL2Z LibSum LibSemi LibHeckeLattice LibGamma0 LibHeckeAct LibCastZ LibHeckePPs
  LibTlatBd LibTlatUp LibTlatUp2 LibTlatUpClosed LibPow2 LibSU2Char LibTlatEuler

section
variable {V : Type} (K : CRing V)

theorem tseq_pair (a d : V) : ∀ k, tseq K a d (k + 1) = (uw K a d k).1 ∧ tseq K a d k = (uw K a d k).2
  | 0 => ⟨rfl, rfl⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := tseq_pair a d k
    refine ⟨?_, h1⟩
    show K.add (K.mul a (tseq K a d (k + 1))) (K.neg (K.mul d (tseq K a d k)))
      = K.add (K.mul a (uw K a d k).1) (K.neg (K.mul d (uw K a d k).2))
    rw [h1, h2]

theorem tseq_chi (a d : V) (k : Nat) : tseq K a d (k + 1) = chi K a d k := (tseq_pair K a d k).1

theorem sum_const_c (c : V) : ∀ n, sum (toSemi K) (fun _ => c) (rng n) = K.mul (castN K n) c
  | 0 => by show K.zero = K.mul K.zero c; lib_ring
  | n + 1 => by
    rw [sum_rng_succ, sum_const_c c n]
    show K.add (K.mul (castN K n) c) c = K.mul (K.add K.one (castN K n)) c; lib_ring

theorem castZ_mul_pc (q : Nat) (c : V) : K.mul (castZ K ((q + 2 : Nat) : Int)) c = pc K q c :=
  (sum_const_c K c (q + 2)).symm

/-- **U_{p^(k+1)} g through the T_{p^k}-eigenvalues of g.** -/
theorem up_satake (q Nl : Nat) (hp : LibPrimePow.Prime (q + 2)) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2)
    (e : Nat → Nat) (he : ∀ k, e k + 1 = (q + 2) ^ k) (g : V × V → V)
    (hg : ∀ γ, G0 Z (Nl : Int) γ → ∀ ω, g (actC K γ ω) = g ω)
    (c : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (lam : Nat → V) (hl : ∀ k ω, Tlat K (e k) g ω = K.mul (lam k) (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul (lam 1) (g ω)) (k : Nat) (ω : V × V) :
    Uq K ((q + 2) ^ (k + 1)) g ω
      = K.add (K.mul (lam (k + 1)) (g ω)) (K.neg (K.mul (lam k) (Bd K (q + 2) g ω))) := by
  have h1 : K.mul (lam (k + 1)) (g ω) = K.mul (chi K (lam 1) (pc K q c) (k + 1)) (g ω) :=
    LibTlatSatake.seq_of_eigen_G0 K Nl q hp e he g hg c hc lam hl ω (k + 1)
  have h0 : K.mul (lam k) (Bd K (q + 2) g ω) = K.mul (chi K (lam 1) (pc K q c) k) (Bd K (q + 2) g ω) :=
    LibTlatSatake.seq_of_eigen_G0 K Nl q hp e he g hg c hc lam hl (actC K (U (q + 2) 0 1) ω) k
  rw [uq_closed_g K q hP (Nl : Int) g hg c (lam 1) hc hT (k + 1) ω, castZ_mul_pc, tseq_chi, tseq_chi, h1, h0]

/-- **Vieta form of χ.** -/
theorem chi_vieta (α β : V) (k : Nat) :
    K.mul (K.add α (K.neg β)) (chi K (K.add α β) (K.mul α β) k)
      = K.add (LibTlatUpPow.pw K α (k + 1)) (K.neg (LibTlatUpPow.pw K β (k + 1))) := by
  rw [← tseq_chi]; exact tseq_vieta K α β (k + 1)
end

end LibTlatUpSatake

#print axioms LibTlatUpSatake.tseq_pair
#print axioms LibTlatUpSatake.tseq_chi
#print axioms LibTlatUpSatake.sum_const_c
#print axioms LibTlatUpSatake.castZ_mul_pc
#print axioms LibTlatUpSatake.up_satake
#print axioms LibTlatUpSatake.chi_vieta
