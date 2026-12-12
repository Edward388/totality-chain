/-
  lang/QuartDiagonal — T43, cycle 254: the diagonal quartic hypersurfaces x₁⁴ + … + x_k⁴ = c in every dimension.

  N_0(c) = [c = 0], N_{k+1}(c) = Σ_a N(a)N_k(c − a), N = 1 + χ + ρ + χ̄. For every k, with s = χ(−1), K = J(ρ, χ):
      N_k(c) = A_k + B_k χ̄(c) + B2_k ρ(c) + B3_k χ(c)   (c ≠ 0),   N_k(0) = C_k,
      A' = (p − 1)A − sB − B2 − sB3 + C,  B' = (B2 + B3)K + C − A,  B2' = B J̄ + B3 J + C − A,  B3' = (B + B2)K̄ + C − A,
      C' = (p − 1)(A + sB + B2 + sB3) + C.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.QuartSurface

namespace QuartDiagonal

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius QuartChar QuartJacobi QuartPrimary QuartDup FermatQuartic QuartTwist QuartTwistCount QuartSurface
open LibRing (castZ castN)

variable (n : Nat)

def Nk (ι : Zp (4 * n + 3 + 1)) : Nat → Zp (4 * n + 3 + 1) → Int × Int
  | 0, c => delta (Cyclo4.cyc4 LibInt.intR) c (ring (4 * n + 3 + 1)).zero
  | k + 1, c => sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (g4 n ι a) (Nk ι k ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg a)))) (LL n)

theorem hp (k : Int × Int) (f : Zp (4 * n + 3 + 1) → Int × Int) : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul k (f a)) (LL n) = (Cyclo4.cyc4 LibInt.intR).mul k (sumK (Cyclo4.cyc4 LibInt.intR) f (LL n)) := (mul_sumK (Cyclo4.cyc4 LibInt.intR) k f (LL n)).symm
theorem hq (k : Int × Int) (f : Zp (4 * n + 3 + 1) → Int × Int) : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (f a) k) (LL n) = (Cyclo4.cyc4 LibInt.intR).mul (sumK (Cyclo4.cyc4 LibInt.intR) f (LL n)) k := (sumK_mul (Cyclo4.cyc4 LibInt.intR) k f (LL n)).symm

theorem SBA (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) (chi4 n ι (om n a))) (LL n) = (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one) := by
  rw [← FermatQuartic.T13 n hpr ι hi, ← refl_om n]; exact sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun a => by rw [om_om]; exact (Cyclo4.cyc4 LibInt.intR).mul_comm _ _) _
theorem SAR (ι : Zp (4 * n + 3 + 1)) : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι a) (rho n ι (om n a))) (LL n) = J2 n ι := by
  rw [← refl_om n]; exact sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun a => by rw [om_om]; exact (Cyclo4.cyc4 LibInt.intR).mul_comm _ _) _
theorem SRB (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (rho n ι a) (chib n ι (om n a))) (LL n) = gconj (J2 n ι) := by
  unfold J2; rw [gconj_sum]
  exact sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun a => by rw [gconj_mul, gconj_rho n hpr ι hi, chib_eq n hpr ι hi]) _
theorem SBR (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) (rho n ι (om n a))) (LL n) = gconj (J2 n ι) := by
  rw [← SRB n hpr ι hi, ← refl_om n]; exact sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun a => by rw [om_om]; exact (Cyclo4.cyc4 LibInt.intR).mul_comm _ _) _
theorem SBB (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) (chib n ι (om n a))) (LL n) = gconj (Jq n (chi4 n ι)) := by rw [← Jb_conj n hpr ι hi]; rfl

theorem scale (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (c : Zp (4 * n + 3 + 1)) (hc : c ≠ (ring (4 * n + 3 + 1)).zero) (F : Zp (4 * n + 3 + 1) → Int × Int) :
    sumK (Cyclo4.cyc4 LibInt.intR) F (LL n) = sumK (Cyclo4.cyc4 LibInt.intR) (fun t => F ((ring (4 * n + 3 + 1)).mul c t)) (LL n) := (CharSumGen.sum_scale (Cyclo4.cyc4 LibInt.intR) (4 * n + 2) hpr F c hc).symm

theorem hct (c t : Zp (4 * n + 3 + 1)) : (ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg ((ring (4 * n + 3 + 1)).mul c t)) = (ring (4 * n + 3 + 1)).mul c (om n t) := by unfold om; lib_ring

theorem Q1c (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (c : Zp (4 * n + 3 + 1)) (hc : c ≠ (ring (4 * n + 3 + 1)).zero) :
    sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (g4 n ι a) (chi4 n ι ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg a)))) (LL n)
      = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι c) (Jq n (chi4 n ι))) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι c) (J2 n ι))) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) := by
  obtain ⟨v1, _, _⟩ := vals n hpr ι hi c hc
  rw [scale n hpr c hc]
  rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ (fun t => (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι c) (chi4 n ι (om n t))) ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι c) (chi4 n ι c)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι t) (chi4 n ι (om n t)))))
      ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι c) (chi4 n ι c)) ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι t) (chi4 n ι (om n t))))) ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι c) (chi4 n ι c)) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι t) (chi4 n ι (om n t))))) (fun t => by
    rw [hct]; unfold g4; rw [chi4_mul n hpr ι hi, chi4_mul n hpr ι hi, rho_mul n hpr ι hi, chib_mul n hpr ι hi]; lib_ring)]
  rw [sumK_add, sumK_add, sumK_add, hp, hp, hp, hp, refl_om n (chi4 n ι), show sumK (Cyclo4.cyc4 LibInt.intR) (chi4 n ι) (LL n) = (Cyclo4.cyc4 LibInt.intR).zero from chi4_sum n hpr ι hi,
    show sumK (Cyclo4.cyc4 LibInt.intR) (fun t => (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι t) (chi4 n ι (om n t))) (LL n) = Jq n (chi4 n ι) from rfl,
    show sumK (Cyclo4.cyc4 LibInt.intR) (fun t => (Cyclo4.cyc4 LibInt.intR).mul (rho n ι t) (chi4 n ι (om n t))) (LL n) = J2 n ι from rfl, SBA n hpr ι hi,
    show (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι c) (chi4 n ι c) = rho n ι c from rfl, show (Cyclo4.cyc4 LibInt.intR).mul (rho n ι c) (chi4 n ι c) = chib n ι c by rw [(Cyclo4.cyc4 LibInt.intR).mul_comm]; exact chi_rho n hpr ι hi c,
    show (Cyclo4.cyc4 LibInt.intR).mul (chib n ι c) (chi4 n ι c) = (Cyclo4.cyc4 LibInt.intR).one by rw [(Cyclo4.cyc4 LibInt.intR).mul_comm]; exact v1]
  lib_ring

theorem Q2c (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (c : Zp (4 * n + 3 + 1)) (hc : c ≠ (ring (4 * n + 3 + 1)).zero) :
    sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (g4 n ι a) (rho n ι ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg a)))) (LL n)
      = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι c) (J2 n ι)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι c) (gconj (J2 n ι))) := by
  obtain ⟨_, _, v3⟩ := vals n hpr ι hi c hc
  rw [scale n hpr c hc]
  rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ (fun t => (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι c) (rho n ι (om n t))) ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι c) (rho n ι c)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι t) (rho n ι (om n t)))))
      ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι c) (rho n ι c)) ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι t) (rho n ι (om n t))))) ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι c) (rho n ι c)) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι t) (rho n ι (om n t))))) (fun t => by
    rw [hct]; unfold g4; rw [chi4_mul n hpr ι hi, rho_mul n hpr ι hi, rho_mul n hpr ι hi, chib_mul n hpr ι hi]; lib_ring)]
  rw [sumK_add, sumK_add, sumK_add, hp, hp, hp, hp, refl_om n (rho n ι), show sumK (Cyclo4.cyc4 LibInt.intR) (rho n ι) (LL n) = (Cyclo4.cyc4 LibInt.intR).zero from rho_sum n hpr ι hi,
    SAR n ι, J_rho n hpr ι hi, SBR n hpr ι hi, chi_rho n hpr ι hi c, chib_rho n hpr ι hi c, v3]
  lib_ring

theorem Q3c (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (c : Zp (4 * n + 3 + 1)) (hc : c ≠ (ring (4 * n + 3 + 1)).zero) :
    sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (g4 n ι a) (chib n ι ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg a)))) (LL n)
      = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι c) (gconj (J2 n ι)))) ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι c) (gconj (Jq n (chi4 n ι)))) := by
  obtain ⟨v1, v2, _⟩ := vals n hpr ι hi c hc
  rw [scale n hpr c hc]
  rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ (fun t => (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι c) (chib n ι (om n t))) ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι c) (chib n ι c)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι t) (chib n ι (om n t)))))
      ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι c) (chib n ι c)) ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι t) (chib n ι (om n t))))) ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι c) (chib n ι c)) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι t) (chib n ι (om n t))))) (fun t => by
    rw [hct]; unfold g4; rw [chi4_mul n hpr ι hi, rho_mul n hpr ι hi, chib_mul n hpr ι hi, chib_mul n hpr ι hi]; lib_ring)]
  rw [sumK_add, sumK_add, sumK_add, hp, hp, hp, hp, refl_om n (chib n ι), show sumK (Cyclo4.cyc4 LibInt.intR) (chib n ι) (LL n) = (Cyclo4.cyc4 LibInt.intR).zero from chib_sum n hpr ι hi,
    FermatQuartic.T13 n hpr ι hi, SRB n hpr ι hi, SBB n hpr ι hi, v1, v2,
    show (Cyclo4.cyc4 LibInt.intR).mul (rho n ι c) (chib n ι c) = chi4 n ι c by rw [(Cyclo4.cyc4 LibInt.intR).mul_comm]; exact chib_rho n hpr ι hi c]
  lib_ring

theorem one_minus (_hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).add (Cyclo4.cyc4 LibInt.intR).one ((Cyclo4.cyc4 LibInt.intR).neg (delta (Cyclo4.cyc4 LibInt.intR) a (ring (4 * n + 3 + 1)).zero))) (LL n) = (Cyclo4.cyc4 LibInt.intR).add (Int.ofNat (4 * n + 3 + 1 + 1), 0) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one) := by
  have T1 : sumK (Cyclo4.cyc4 LibInt.intR) (fun _ : Zp (4 * n + 3 + 1) => (Cyclo4.cyc4 LibInt.intR).one) (LL n) = (Int.ofNat (4 * n + 3 + 1 + 1), 0) := sum_oneq n _
  rw [sumK_add, QuartCyclo.sC_neg n, T1, show sumK (Cyclo4.cyc4 LibInt.intR) (fun a => delta (Cyclo4.cyc4 LibInt.intR) a (ring (4 * n + 3 + 1)).zero) (LL n) = (Cyclo4.cyc4 LibInt.intR).one from CMInert.complete_allZ (4 * n + 3 + 1) (Cyclo4.cyc4 LibInt.intR) (ring (4 * n + 3 + 1)).zero]

theorem pt_vals (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (a : Zp (4 * n + 3 + 1)) :
    (Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) (chi4 n ι a) = (Cyclo4.cyc4 LibInt.intR).add (Cyclo4.cyc4 LibInt.intR).one ((Cyclo4.cyc4 LibInt.intR).neg (delta (Cyclo4.cyc4 LibInt.intR) a (ring (4 * n + 3 + 1)).zero)) ∧
    (Cyclo4.cyc4 LibInt.intR).mul (rho n ι a) (rho n ι a) = (Cyclo4.cyc4 LibInt.intR).add (Cyclo4.cyc4 LibInt.intR).one ((Cyclo4.cyc4 LibInt.intR).neg (delta (Cyclo4.cyc4 LibInt.intR) a (ring (4 * n + 3 + 1)).zero)) ∧
    (Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) (chib n ι a) = rho n ι a := by
  by_cases ha : a = (ring (4 * n + 3 + 1)).zero
  · rw [ha, chib_zero, rho_zero, show chi4 n ι (ring (4 * n + 3 + 1)).zero = (Cyclo4.cyc4 LibInt.intR).zero from chi4_zero n ι]; unfold delta; rw [ite_pos' _ _ rfl]
    exact ⟨by lib_ring, by lib_ring, by lib_ring⟩
  · obtain ⟨v1, v2, v3⟩ := vals n hpr ι hi a ha
    unfold delta; rw [ite_neg' _ _ ha]
    exact ⟨by rw [(Cyclo4.cyc4 LibInt.intR).mul_comm, v1]; lib_ring, by rw [v3]; lib_ring, v2⟩

theorem Zs (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) :
    sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (g4 n ι a) (chi4 n ι ((ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).zero ((ring (4 * n + 3 + 1)).neg a)))) (LL n) = (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).add (Int.ofNat (4 * n + 3 + 1 + 1), 0) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) ∧
    sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (g4 n ι a) (rho n ι ((ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).zero ((ring (4 * n + 3 + 1)).neg a)))) (LL n) = (Cyclo4.cyc4 LibInt.intR).add (Int.ofNat (4 * n + 3 + 1 + 1), 0) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one) ∧
    sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (g4 n ι a) (chib n ι ((ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).zero ((ring (4 * n + 3 + 1)).neg a)))) (LL n) = (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).add (Int.ofNat (4 * n + 3 + 1 + 1), 0) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) := by
  have hm : ∀ a, (ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).zero ((ring (4 * n + 3 + 1)).neg a) = (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) a := fun a => by lib_ring
  have SA : sumK (Cyclo4.cyc4 LibInt.intR) (chi4 n ι) (LL n) = (Cyclo4.cyc4 LibInt.intR).zero := chi4_sum n hpr ι hi
  have SR : sumK (Cyclo4.cyc4 LibInt.intR) (rho n ι) (LL n) = (Cyclo4.cyc4 LibInt.intR).zero := rho_sum n hpr ι hi
  have SB : sumK (Cyclo4.cyc4 LibInt.intR) (chib n ι) (LL n) = (Cyclo4.cyc4 LibInt.intR).zero := chib_sum n hpr ι hi
  have breal : chib n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) = chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) := by
    rw [chib_eq n hpr ι hi]; rcases FermatQuartic.m1_real n hpr ι hi with e | e <;> rw [e] <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ (fun a => (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (chi4 n ι a) (rho n ι a)) (chib n ι a)) ((Cyclo4.cyc4 LibInt.intR).add (Cyclo4.cyc4 LibInt.intR).one ((Cyclo4.cyc4 LibInt.intR).neg (delta (Cyclo4.cyc4 LibInt.intR) a (ring (4 * n + 3 + 1)).zero))))) (fun a => by
      rw [hm, chi4_mul n hpr ι hi]; unfold g4 rho; rw [chib_eq n hpr ι hi a]
      by_cases ha : a = (ring (4 * n + 3 + 1)).zero
      · rw [ha, show chi4 n ι (ring (4 * n + 3 + 1)).zero = (0, 0) from chi4_zero n ι]; unfold delta; rw [ite_pos' _ _ rfl]
        rcases FermatQuartic.m1_real n hpr ι hi with f | f <;> (try rw [f]) <;> rfl
      · unfold delta; rw [ite_neg' _ _ ha]
        rcases ResidueCriterion.chi4_cases n ι a with e | e | e | e | e
        · exact absurd e (chi4_ne n hpr ι hi a ha)
        all_goals (rw [e]; rcases FermatQuartic.m1_real n hpr ι hi with f | f <;> (try rw [f]) <;> rfl))]
    rw [hp, sumK_add, sumK_add, sumK_add, SA, SR, SB, one_minus n hpr]; lib_ring
  · rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ (fun a => (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (rho n ι a) (chib n ι a)) (chi4 n ι a)) ((Cyclo4.cyc4 LibInt.intR).add (Cyclo4.cyc4 LibInt.intR).one ((Cyclo4.cyc4 LibInt.intR).neg (delta (Cyclo4.cyc4 LibInt.intR) a (ring (4 * n + 3 + 1)).zero)))) (fun a => by
      rw [hm, rho_mul n hpr ι hi, rho_neg1 n hpr ι hi]; unfold g4 rho; rw [chib_eq n hpr ι hi a]
      by_cases ha : a = (ring (4 * n + 3 + 1)).zero
      · rw [ha, show chi4 n ι (ring (4 * n + 3 + 1)).zero = (0, 0) from chi4_zero n ι]; unfold delta; rw [ite_pos' _ _ rfl]
        rcases FermatQuartic.m1_real n hpr ι hi with f | f <;> (try rw [f]) <;> rfl
      · unfold delta; rw [ite_neg' _ _ ha]
        rcases ResidueCriterion.chi4_cases n ι a with e | e | e | e | e
        · exact absurd e (chi4_ne n hpr ι hi a ha)
        all_goals (rw [e]; rcases FermatQuartic.m1_real n hpr ι hi with f | f <;> (try rw [f]) <;> rfl))]
    rw [sumK_add, sumK_add, sumK_add, SA, SR, SB, one_minus n hpr]; lib_ring
  · rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ (fun a => (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (chib n ι a) (chi4 n ι a)) (rho n ι a)) ((Cyclo4.cyc4 LibInt.intR).add (Cyclo4.cyc4 LibInt.intR).one ((Cyclo4.cyc4 LibInt.intR).neg (delta (Cyclo4.cyc4 LibInt.intR) a (ring (4 * n + 3 + 1)).zero))))) (fun a => by
      rw [hm, chib_mul n hpr ι hi, breal]; unfold g4 rho; rw [chib_eq n hpr ι hi a]
      by_cases ha : a = (ring (4 * n + 3 + 1)).zero
      · rw [ha, show chi4 n ι (ring (4 * n + 3 + 1)).zero = (0, 0) from chi4_zero n ι]; unfold delta; rw [ite_pos' _ _ rfl]
        rcases FermatQuartic.m1_real n hpr ι hi with f | f <;> (try rw [f]) <;> rfl
      · unfold delta; rw [ite_neg' _ _ ha]
        rcases ResidueCriterion.chi4_cases n ι a with e | e | e | e | e
        · exact absurd e (chi4_ne n hpr ι hi a ha)
        all_goals (rw [e]; rcases FermatQuartic.m1_real n hpr ι hi with f | f <;> (try rw [f]) <;> rfl))]
    rw [hp, sumK_add, sumK_add, sumK_add, SA, SR, SB, one_minus n hpr]; lib_ring

def sP : Int × Int := (Cyclo4.cyc4 LibInt.intR).add (Int.ofNat (4 * n + 3 + 1 + 1), 0) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)

theorem step (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (k : Nat) (A B B2 B3 Cc : Int × Int)
    (hne : ∀ c, c ≠ (ring (4 * n + 3 + 1)).zero → Nk n ι k c = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add A ((Cyclo4.cyc4 LibInt.intR).mul B (chib n ι c))) ((Cyclo4.cyc4 LibInt.intR).mul B2 (rho n ι c))) ((Cyclo4.cyc4 LibInt.intR).mul B3 (chi4 n ι c)))
    (h0 : Nk n ι k (ring (4 * n + 3 + 1)).zero = Cc) :
    (∀ c, c ≠ (ring (4 * n + 3 + 1)).zero → Nk n ι (k + 1) c = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add
        ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (sP n) A) ((Cyclo4.cyc4 LibInt.intR).neg ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) B) B2) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) B3)))) Cc)
        ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).add B2 B3) (J2 n ι)) ((Cyclo4.cyc4 LibInt.intR).add Cc ((Cyclo4.cyc4 LibInt.intR).neg A))) (chib n ι c)))
        ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul B (gconj (Jq n (chi4 n ι)))) ((Cyclo4.cyc4 LibInt.intR).mul B3 (Jq n (chi4 n ι)))) ((Cyclo4.cyc4 LibInt.intR).add Cc ((Cyclo4.cyc4 LibInt.intR).neg A))) (rho n ι c)))
        ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).add B B2) (gconj (J2 n ι))) ((Cyclo4.cyc4 LibInt.intR).add Cc ((Cyclo4.cyc4 LibInt.intR).neg A))) (chi4 n ι c))) ∧
    Nk n ι (k + 1) (ring (4 * n + 3 + 1)).zero = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (sP n) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add A ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) B)) B2) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) B3))) Cc := by
  have split : ∀ c a, Nk n ι k ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg a)) = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add A ((Cyclo4.cyc4 LibInt.intR).mul B (chib n ι ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg a)))))
      ((Cyclo4.cyc4 LibInt.intR).mul B2 (rho n ι ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg a))))) ((Cyclo4.cyc4 LibInt.intR).mul B3 (chi4 n ι ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg a)))))
      ((Cyclo4.cyc4 LibInt.intR).mul (delta (Cyclo4.cyc4 LibInt.intR) a c) ((Cyclo4.cyc4 LibInt.intR).add Cc ((Cyclo4.cyc4 LibInt.intR).neg A))) := fun c a => by
    by_cases ha : a = c
    · rw [ha, show (ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg c) = (ring (4 * n + 3 + 1)).zero by lib_ring, h0, chib_zero, rho_zero, show chi4 n ι (ring (4 * n + 3 + 1)).zero = (Cyclo4.cyc4 LibInt.intR).zero from chi4_zero n ι]
      unfold delta; rw [ite_pos' _ _ rfl]; lib_ring
    · have h1 : (ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg a) ≠ (ring (4 * n + 3 + 1)).zero := fun e => ha (by calc a = (ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg a))) := by lib_ring
                                                                    _ = c := by rw [e]; lib_ring)
      rw [hne _ h1]; unfold delta; rw [ite_neg' _ _ ha]; lib_ring
  have gen : ∀ c, Nk n ι (k + 1) c = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (sumK (Cyclo4.cyc4 LibInt.intR) (g4 n ι) (LL n)) A)
      ((Cyclo4.cyc4 LibInt.intR).mul B (sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (g4 n ι a) (chib n ι ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg a)))) (LL n))))
      ((Cyclo4.cyc4 LibInt.intR).mul B2 (sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (g4 n ι a) (rho n ι ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg a)))) (LL n))))
      ((Cyclo4.cyc4 LibInt.intR).mul B3 (sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (g4 n ι a) (chi4 n ι ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg a)))) (LL n))))
      ((Cyclo4.cyc4 LibInt.intR).mul (g4 n ι c) ((Cyclo4.cyc4 LibInt.intR).add Cc ((Cyclo4.cyc4 LibInt.intR).neg A))) := fun c => by
    show sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (g4 n ι a) (Nk n ι k ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg a)))) (LL n) = _
    rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun a => by rw [split c a])]
    rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ (fun a => (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (g4 n ι a) A) ((Cyclo4.cyc4 LibInt.intR).mul B ((Cyclo4.cyc4 LibInt.intR).mul (g4 n ι a) (chib n ι ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg a))))))
        ((Cyclo4.cyc4 LibInt.intR).mul B2 ((Cyclo4.cyc4 LibInt.intR).mul (g4 n ι a) (rho n ι ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg a)))))) ((Cyclo4.cyc4 LibInt.intR).mul B3 ((Cyclo4.cyc4 LibInt.intR).mul (g4 n ι a) (chi4 n ι ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg a))))))
        ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (delta (Cyclo4.cyc4 LibInt.intR) a c) (g4 n ι a)) ((Cyclo4.cyc4 LibInt.intR).add Cc ((Cyclo4.cyc4 LibInt.intR).neg A)))) (fun a => by lib_ring)]
    rw [sumK_add, sumK_add, sumK_add, sumK_add, hq, hp, hp, hp, hq, FiniteRecChain.pick (Cyclo4.cyc4 LibInt.intR) (LL n) (CMInert.complete_allZ (4 * n + 3 + 1) (Cyclo4.cyc4 LibInt.intR)) (g4 n ι) c]
  constructor
  · intro c hc
    rw [gen c, QuartSurface.g4_sum n hpr ι hi, Q3c n hpr ι hi c hc, Q2c n hpr ι hi c hc, Q1c n hpr ι hi c hc]
    unfold g4 sP; lib_ring
  · obtain ⟨z1, z2, z3⟩ := Zs n hpr ι hi
    rw [gen (ring (4 * n + 3 + 1)).zero, QuartSurface.g4_sum n hpr ι hi, z1, z2, z3]
    have g0 : g4 n ι (ring (4 * n + 3 + 1)).zero = (Cyclo4.cyc4 LibInt.intR).one := by
      unfold g4; rw [chib_zero, rho_zero, show chi4 n ι (ring (4 * n + 3 + 1)).zero = (Cyclo4.cyc4 LibInt.intR).zero from chi4_zero n ι]; lib_ring
    rw [g0]; unfold sP; lib_ring

/-- (A, B, B2, B3, C). -/
def Sq (ι : Zp (4 * n + 3 + 1)) : Nat → (Int × Int) × (Int × Int) × (Int × Int) × (Int × Int) × (Int × Int)
  | 0 => ((Cyclo4.cyc4 LibInt.intR).zero, (Cyclo4.cyc4 LibInt.intR).zero, (Cyclo4.cyc4 LibInt.intR).zero, (Cyclo4.cyc4 LibInt.intR).zero, (Cyclo4.cyc4 LibInt.intR).one)
  | k + 1 =>
    let A := (Sq ι k).1
    let B := (Sq ι k).2.1
    let B2 := (Sq ι k).2.2.1
    let B3 := (Sq ι k).2.2.2.1
    let Cc := (Sq ι k).2.2.2.2
    ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (sP n) A) ((Cyclo4.cyc4 LibInt.intR).neg ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) B) B2) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) B3)))) Cc,
     (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).add B2 B3) (J2 n ι)) ((Cyclo4.cyc4 LibInt.intR).add Cc ((Cyclo4.cyc4 LibInt.intR).neg A)),
     (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul B (gconj (Jq n (chi4 n ι)))) ((Cyclo4.cyc4 LibInt.intR).mul B3 (Jq n (chi4 n ι)))) ((Cyclo4.cyc4 LibInt.intR).add Cc ((Cyclo4.cyc4 LibInt.intR).neg A)),
     (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).add B B2) (gconj (J2 n ι))) ((Cyclo4.cyc4 LibInt.intR).add Cc ((Cyclo4.cyc4 LibInt.intR).neg A)),
     (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (sP n) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add A ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) B)) B2) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) B3))) Cc)

/-- **Diagonal quartic hypersurfaces in every dimension.** -/
theorem diagonal (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) : ∀ k : Nat,
    (∀ c, c ≠ (ring (4 * n + 3 + 1)).zero → Nk n ι k c = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (Sq n ι k).1 ((Cyclo4.cyc4 LibInt.intR).mul (Sq n ι k).2.1 (chib n ι c))) ((Cyclo4.cyc4 LibInt.intR).mul (Sq n ι k).2.2.1 (rho n ι c))) ((Cyclo4.cyc4 LibInt.intR).mul (Sq n ι k).2.2.2.1 (chi4 n ι c))) ∧
    Nk n ι k (ring (4 * n + 3 + 1)).zero = (Sq n ι k).2.2.2.2
  | 0 => by
    constructor
    · intro c hc
      show delta (Cyclo4.cyc4 LibInt.intR) c (ring (4 * n + 3 + 1)).zero = _
      unfold delta; rw [ite_neg' _ _ hc]; show (Cyclo4.cyc4 LibInt.intR).zero = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (Cyclo4.cyc4 LibInt.intR).zero ((Cyclo4.cyc4 LibInt.intR).mul (Cyclo4.cyc4 LibInt.intR).zero _)) ((Cyclo4.cyc4 LibInt.intR).mul (Cyclo4.cyc4 LibInt.intR).zero _)) ((Cyclo4.cyc4 LibInt.intR).mul (Cyclo4.cyc4 LibInt.intR).zero _); lib_ring
    · show delta (Cyclo4.cyc4 LibInt.intR) (ring (4 * n + 3 + 1)).zero (ring (4 * n + 3 + 1)).zero = (Cyclo4.cyc4 LibInt.intR).one
      unfold delta; exact ite_pos' _ _ rfl
  | k + 1 => by
    have ih := diagonal hpr ι hi k
    exact step n hpr ι hi k _ _ _ _ _ ih.1 ih.2

/-! ## diagonal quartic forms with coefficients: the nine basic sums -/

theorem PAA (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (c : Zp (4 * n + 3 + 1)) (hc : c ≠ (ring (4 * n + 3 + 1)).zero) :
    sumK (Cyclo4.cyc4 LibInt.intR) (fun u => (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι u) (chi4 n ι ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg u)))) (LL n) = (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι c) (chi4 n ι c)) (Jq n (chi4 n ι)) := by
  rw [scale n hpr c hc, sumK_ext (Cyclo4.cyc4 LibInt.intR) _ (fun t => (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι c) (chi4 n ι c)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι t) (chi4 n ι (om n t)))) (fun t => by
    rw [hct, chi4_mul n hpr ι hi, chi4_mul n hpr ι hi]; lib_ring), hp]
  rfl

theorem PAR (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (c : Zp (4 * n + 3 + 1)) (hc : c ≠ (ring (4 * n + 3 + 1)).zero) :
    sumK (Cyclo4.cyc4 LibInt.intR) (fun u => (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι u) (rho n ι ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg u)))) (LL n) = (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι c) (rho n ι c)) (J2 n ι) := by
  rw [scale n hpr c hc, sumK_ext (Cyclo4.cyc4 LibInt.intR) _ (fun t => (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι c) (rho n ι c)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι t) (rho n ι (om n t)))) (fun t => by
    rw [hct, chi4_mul n hpr ι hi, rho_mul n hpr ι hi]; lib_ring), hp]
  congr 1
  exact SAR n ι

theorem PAB (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (c : Zp (4 * n + 3 + 1)) (hc : c ≠ (ring (4 * n + 3 + 1)).zero) :
    sumK (Cyclo4.cyc4 LibInt.intR) (fun u => (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι u) (chib n ι ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg u)))) (LL n) = (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι c) (chib n ι c)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) := by
  rw [scale n hpr c hc, sumK_ext (Cyclo4.cyc4 LibInt.intR) _ (fun t => (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι c) (chib n ι c)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι t) (chib n ι (om n t)))) (fun t => by
    rw [hct, chi4_mul n hpr ι hi, chib_mul n hpr ι hi]; lib_ring), hp]
  congr 1
  exact FermatQuartic.T13 n hpr ι hi

theorem PRA (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (c : Zp (4 * n + 3 + 1)) (hc : c ≠ (ring (4 * n + 3 + 1)).zero) :
    sumK (Cyclo4.cyc4 LibInt.intR) (fun u => (Cyclo4.cyc4 LibInt.intR).mul (rho n ι u) (chi4 n ι ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg u)))) (LL n) = (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι c) (chi4 n ι c)) (J2 n ι) := by
  rw [scale n hpr c hc, sumK_ext (Cyclo4.cyc4 LibInt.intR) _ (fun t => (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι c) (chi4 n ι c)) ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι t) (chi4 n ι (om n t)))) (fun t => by
    rw [hct, rho_mul n hpr ι hi, chi4_mul n hpr ι hi]; lib_ring), hp]
  rfl

theorem PRR (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (c : Zp (4 * n + 3 + 1)) (hc : c ≠ (ring (4 * n + 3 + 1)).zero) :
    sumK (Cyclo4.cyc4 LibInt.intR) (fun u => (Cyclo4.cyc4 LibInt.intR).mul (rho n ι u) (rho n ι ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg u)))) (LL n) = (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι c) (rho n ι c)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one) := by
  rw [scale n hpr c hc, sumK_ext (Cyclo4.cyc4 LibInt.intR) _ (fun t => (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι c) (rho n ι c)) ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι t) (rho n ι (om n t)))) (fun t => by
    rw [hct, rho_mul n hpr ι hi, rho_mul n hpr ι hi]; lib_ring), hp]
  congr 1
  exact J_rho n hpr ι hi

theorem PRB (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (c : Zp (4 * n + 3 + 1)) (hc : c ≠ (ring (4 * n + 3 + 1)).zero) :
    sumK (Cyclo4.cyc4 LibInt.intR) (fun u => (Cyclo4.cyc4 LibInt.intR).mul (rho n ι u) (chib n ι ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg u)))) (LL n) = (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι c) (chib n ι c)) (gconj (J2 n ι)) := by
  rw [scale n hpr c hc, sumK_ext (Cyclo4.cyc4 LibInt.intR) _ (fun t => (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι c) (chib n ι c)) ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι t) (chib n ι (om n t)))) (fun t => by
    rw [hct, rho_mul n hpr ι hi, chib_mul n hpr ι hi]; lib_ring), hp]
  congr 1
  exact SRB n hpr ι hi

theorem PBA (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (c : Zp (4 * n + 3 + 1)) (hc : c ≠ (ring (4 * n + 3 + 1)).zero) :
    sumK (Cyclo4.cyc4 LibInt.intR) (fun u => (Cyclo4.cyc4 LibInt.intR).mul (chib n ι u) (chi4 n ι ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg u)))) (LL n) = (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι c) (chi4 n ι c)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) := by
  rw [scale n hpr c hc, sumK_ext (Cyclo4.cyc4 LibInt.intR) _ (fun t => (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι c) (chi4 n ι c)) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι t) (chi4 n ι (om n t)))) (fun t => by
    rw [hct, chib_mul n hpr ι hi, chi4_mul n hpr ι hi]; lib_ring), hp]
  congr 1
  exact SBA n hpr ι hi

theorem PBR (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (c : Zp (4 * n + 3 + 1)) (hc : c ≠ (ring (4 * n + 3 + 1)).zero) :
    sumK (Cyclo4.cyc4 LibInt.intR) (fun u => (Cyclo4.cyc4 LibInt.intR).mul (chib n ι u) (rho n ι ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg u)))) (LL n) = (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι c) (rho n ι c)) (gconj (J2 n ι)) := by
  rw [scale n hpr c hc, sumK_ext (Cyclo4.cyc4 LibInt.intR) _ (fun t => (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι c) (rho n ι c)) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι t) (rho n ι (om n t)))) (fun t => by
    rw [hct, chib_mul n hpr ι hi, rho_mul n hpr ι hi]; lib_ring), hp]
  congr 1
  exact SBR n hpr ι hi

theorem PBB (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (c : Zp (4 * n + 3 + 1)) (hc : c ≠ (ring (4 * n + 3 + 1)).zero) :
    sumK (Cyclo4.cyc4 LibInt.intR) (fun u => (Cyclo4.cyc4 LibInt.intR).mul (chib n ι u) (chib n ι ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg u)))) (LL n) = (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι c) (chib n ι c)) (gconj (Jq n (chi4 n ι))) := by
  rw [scale n hpr c hc, sumK_ext (Cyclo4.cyc4 LibInt.intR) _ (fun t => (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι c) (chib n ι c)) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι t) (chib n ι (om n t)))) (fun t => by
    rw [hct, chib_mul n hpr ι hi, chib_mul n hpr ι hi]; lib_ring), hp]
  congr 1
  exact SBB n hpr ι hi

/-! ## forms with coefficients -/

def Nf (ι : Zp (4 * n + 3 + 1)) : List (Zp (4 * n + 3 + 1)) → Zp (4 * n + 3 + 1) → Int × Int
  | [], c => delta (Cyclo4.cyc4 LibInt.intR) c (ring (4 * n + 3 + 1)).zero
  | a :: as, c => sumK (Cyclo4.cyc4 LibInt.intR) (fun x => Nf ι as ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg ((ring (4 * n + 3 + 1)).mul a (q4 n x))))) (LL n)

/-- #{a x⁴ = u} = 1 + χ̄(a)χ(u) + ρ(a)ρ(u) + χ(a)χ̄(u). -/
def wt (ι a u : Zp (4 * n + 3 + 1)) : Int × Int :=
  (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (Cyclo4.cyc4 LibInt.intR).one ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) (chi4 n ι u))) ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι a) (rho n ι u))) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι a) (chib n ι u))

theorem conv_a (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (a : Zp (4 * n + 3 + 1)) (ha : a ≠ (ring (4 * n + 3 + 1)).zero) (F : Zp (4 * n + 3 + 1) → Int × Int) :
    sumK (Cyclo4.cyc4 LibInt.intR) (fun x => F ((ring (4 * n + 3 + 1)).mul a (q4 n x))) (LL n) = sumK (Cyclo4.cyc4 LibInt.intR) (fun u => (Cyclo4.cyc4 LibInt.intR).mul (wt n ι a u) (F u)) (LL n) := by
  rw [FermatQuartic.step2 n hpr ι hi (fun v => F ((ring (4 * n + 3 + 1)).mul a v))]
  have hiv := CharSumGen.iv_mul (4 * n + 2) hpr a ha
  rw [← FiniteRecChain.reindex (Cyclo4.cyc4 LibInt.intR) (LL n) (CMInert.complete_allZ (4 * n + 3 + 1) (Cyclo4.cyc4 LibInt.intR)) ((ring (4 * n + 3 + 1)).mul a) ((ring (4 * n + 3 + 1)).mul (CharSumGen.iv (4 * n + 2) a))
    (fun x => by rw [← (ring (4 * n + 3 + 1)).mul_assoc, hiv]; lib_ring) (fun y => by rw [← (ring (4 * n + 3 + 1)).mul_assoc, (ring (4 * n + 3 + 1)).mul_comm a, hiv]; lib_ring) (fun u => (Cyclo4.cyc4 LibInt.intR).mul (wt n ι a u) (F u))]
  obtain ⟨v1, _, v3⟩ := vals n hpr ι hi a ha
  exact sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun v => by
    show (Cyclo4.cyc4 LibInt.intR).mul (g4 n ι v) (F ((ring (4 * n + 3 + 1)).mul a v)) = (Cyclo4.cyc4 LibInt.intR).mul (wt n ι a ((ring (4 * n + 3 + 1)).mul a v)) (F ((ring (4 * n + 3 + 1)).mul a v))
    unfold wt g4
    rw [chi4_mul n hpr ι hi, rho_mul n hpr ι hi, chib_mul n hpr ι hi]
    rw [show (Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι a) (chi4 n ι v)) = (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι a) (chib n ι a)) (chi4 n ι v) by lib_ring,
      show (Cyclo4.cyc4 LibInt.intR).mul (rho n ι a) ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι a) (rho n ι v)) = (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι a) (rho n ι a)) (rho n ι v) by lib_ring,
      show (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι a) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) (chib n ι v)) = (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι a) (chib n ι a)) (chib n ι v) by lib_ring, v1, v3]; lib_ring) _

theorem wt_sum (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (a : Zp (4 * n + 3 + 1)) : sumK (Cyclo4.cyc4 LibInt.intR) (wt n ι a) (LL n) = (Int.ofNat (4 * n + 3 + 1 + 1), 0) := by
  unfold wt
  have T1 : sumK (Cyclo4.cyc4 LibInt.intR) (fun _ : Zp (4 * n + 3 + 1) => (Cyclo4.cyc4 LibInt.intR).one) (LL n) = (Int.ofNat (4 * n + 3 + 1 + 1), 0) := sum_oneq n _
  rw [sumK_add, sumK_add, sumK_add, T1, hp, hp, hp, show sumK (Cyclo4.cyc4 LibInt.intR) (chi4 n ι) (LL n) = (Cyclo4.cyc4 LibInt.intR).zero from chi4_sum n hpr ι hi,
    show sumK (Cyclo4.cyc4 LibInt.intR) (rho n ι) (LL n) = (Cyclo4.cyc4 LibInt.intR).zero from rho_sum n hpr ι hi, show sumK (Cyclo4.cyc4 LibInt.intR) (chib n ι) (LL n) = (Cyclo4.cyc4 LibInt.intR).zero from chib_sum n hpr ι hi]
  lib_ring

theorem idents (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (u : Zp (4 * n + 3 + 1)) :
    (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι u) (chib n ι u) = (Cyclo4.cyc4 LibInt.intR).add (Cyclo4.cyc4 LibInt.intR).one ((Cyclo4.cyc4 LibInt.intR).neg (delta (Cyclo4.cyc4 LibInt.intR) u (ring (4 * n + 3 + 1)).zero)) ∧
    (Cyclo4.cyc4 LibInt.intR).mul (rho n ι u) (rho n ι u) = (Cyclo4.cyc4 LibInt.intR).add (Cyclo4.cyc4 LibInt.intR).one ((Cyclo4.cyc4 LibInt.intR).neg (delta (Cyclo4.cyc4 LibInt.intR) u (ring (4 * n + 3 + 1)).zero)) ∧
    (Cyclo4.cyc4 LibInt.intR).mul (chib n ι u) (chib n ι u) = rho n ι u ∧ (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι u) (chi4 n ι u) = rho n ι u ∧
    (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι u) (rho n ι u) = chib n ι u ∧ (Cyclo4.cyc4 LibInt.intR).mul (rho n ι u) (chi4 n ι u) = chib n ι u ∧
    (Cyclo4.cyc4 LibInt.intR).mul (chib n ι u) (rho n ι u) = chi4 n ι u ∧ (Cyclo4.cyc4 LibInt.intR).mul (rho n ι u) (chib n ι u) = chi4 n ι u ∧
    (Cyclo4.cyc4 LibInt.intR).mul (chib n ι u) (chi4 n ι u) = (Cyclo4.cyc4 LibInt.intR).add (Cyclo4.cyc4 LibInt.intR).one ((Cyclo4.cyc4 LibInt.intR).neg (delta (Cyclo4.cyc4 LibInt.intR) u (ring (4 * n + 3 + 1)).zero)) := by
  obtain ⟨p1, p2, p3⟩ := pt_vals n hpr ι hi u
  exact ⟨by rw [(Cyclo4.cyc4 LibInt.intR).mul_comm]; exact p1, p2, p3, rfl, chi_rho n hpr ι hi u, by rw [(Cyclo4.cyc4 LibInt.intR).mul_comm]; exact chi_rho n hpr ι hi u,
    chib_rho n hpr ι hi u, by rw [(Cyclo4.cyc4 LibInt.intR).mul_comm]; exact chib_rho n hpr ι hi u, p1⟩

theorem ZW (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (a : Zp (4 * n + 3 + 1)) :
    sumK (Cyclo4.cyc4 LibInt.intR) (fun u => (Cyclo4.cyc4 LibInt.intR).mul (wt n ι a u) (chib n ι ((ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).zero ((ring (4 * n + 3 + 1)).neg u)))) (LL n) = (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) (sP n)) ∧
    sumK (Cyclo4.cyc4 LibInt.intR) (fun u => (Cyclo4.cyc4 LibInt.intR).mul (wt n ι a u) (rho n ι ((ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).zero ((ring (4 * n + 3 + 1)).neg u)))) (LL n) = (Cyclo4.cyc4 LibInt.intR).mul (rho n ι a) (sP n) ∧
    sumK (Cyclo4.cyc4 LibInt.intR) (fun u => (Cyclo4.cyc4 LibInt.intR).mul (wt n ι a u) (chi4 n ι ((ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).zero ((ring (4 * n + 3 + 1)).neg u)))) (LL n) = (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι a) (sP n)) := by
  have hm : ∀ u, (ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).zero ((ring (4 * n + 3 + 1)).neg u) = (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) u := fun u => by lib_ring
  have SA : sumK (Cyclo4.cyc4 LibInt.intR) (chi4 n ι) (LL n) = (Cyclo4.cyc4 LibInt.intR).zero := chi4_sum n hpr ι hi
  have SR : sumK (Cyclo4.cyc4 LibInt.intR) (rho n ι) (LL n) = (Cyclo4.cyc4 LibInt.intR).zero := rho_sum n hpr ι hi
  have SB : sumK (Cyclo4.cyc4 LibInt.intR) (chib n ι) (LL n) = (Cyclo4.cyc4 LibInt.intR).zero := chib_sum n hpr ι hi
  have breal : chib n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) = chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) := by
    rw [chib_eq n hpr ι hi]; rcases FermatQuartic.m1_real n hpr ι hi with e | e <;> rw [e] <;> rfl
  have OM := one_minus n hpr
  refine ⟨?_, ?_, ?_⟩
  · rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ (fun u => (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (chib n ι u) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) ((Cyclo4.cyc4 LibInt.intR).add (Cyclo4.cyc4 LibInt.intR).one ((Cyclo4.cyc4 LibInt.intR).neg (delta (Cyclo4.cyc4 LibInt.intR) u (ring (4 * n + 3 + 1)).zero)))))
        ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι a) (chi4 n ι u))) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι a) (rho n ι u)))) (fun u => by
      obtain ⟨i1, _, i3, _, _, _, _, i8, _⟩ := idents n hpr ι hi u
      rw [hm, chib_mul n hpr ι hi, breal]; unfold wt
      calc _ = (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (chib n ι u) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι u) (chib n ι u))))
                ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι a) ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι u) (chib n ι u)))) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι a) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι u) (chib n ι u)))) := by lib_ring
        _ = _ := by rw [i1, i8, i3])]
    rw [hp, sumK_add, sumK_add, sumK_add, hp, hp, hp, SB, OM, SA, SR]; unfold sP; lib_ring
  · rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ (fun u => (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (rho n ι u) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) (chib n ι u))) ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι a) ((Cyclo4.cyc4 LibInt.intR).add (Cyclo4.cyc4 LibInt.intR).one ((Cyclo4.cyc4 LibInt.intR).neg (delta (Cyclo4.cyc4 LibInt.intR) u (ring (4 * n + 3 + 1)).zero)))))
        ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι a) (chi4 n ι u))) (fun u => by
      obtain ⟨_, i2, _, _, i5, _, i7, _, _⟩ := idents n hpr ι hi u
      rw [hm, rho_mul n hpr ι hi, rho_neg1 n hpr ι hi]; unfold wt
      calc _ = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (rho n ι u) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι u) (rho n ι u))))
                ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι a) ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι u) (rho n ι u)))) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι a) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι u) (rho n ι u))) := by lib_ring
        _ = _ := by rw [i5, i2, i7])]
    rw [sumK_add, sumK_add, sumK_add, hp, hp, hp, SB, OM, SA, SR]; unfold sP; lib_ring
  · rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ (fun u => (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (chi4 n ι u) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) (rho n ι u)))
        ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι a) (chib n ι u))) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι a) ((Cyclo4.cyc4 LibInt.intR).add (Cyclo4.cyc4 LibInt.intR).one ((Cyclo4.cyc4 LibInt.intR).neg (delta (Cyclo4.cyc4 LibInt.intR) u (ring (4 * n + 3 + 1)).zero)))))) (fun u => by
      obtain ⟨_, _, _, i4, _, i6, _, _, i9⟩ := idents n hpr ι hi u
      rw [hm, chi4_mul n hpr ι hi]; unfold wt
      calc _ = (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (chi4 n ι u) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι u) (chi4 n ι u))))
                ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι a) ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι u) (chi4 n ι u)))) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι a) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι u) (chi4 n ι u)))) := by lib_ring
        _ = _ := by rw [i4, i6, i9])]
    rw [hp, sumK_add, sumK_add, sumK_add, hp, hp, hp, SA, SR, SB, OM]; unfold sP; lib_ring

theorem shift0 (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (c : Zp (4 * n + 3 + 1)) :
    sumK (Cyclo4.cyc4 LibInt.intR) (fun u => chi4 n ι ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg u))) (LL n) = (Cyclo4.cyc4 LibInt.intR).zero ∧ sumK (Cyclo4.cyc4 LibInt.intR) (fun u => rho n ι ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg u))) (LL n) = (Cyclo4.cyc4 LibInt.intR).zero ∧
    sumK (Cyclo4.cyc4 LibInt.intR) (fun u => chib n ι ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg u))) (LL n) = (Cyclo4.cyc4 LibInt.intR).zero := by
  have r : ∀ G : Zp (4 * n + 3 + 1) → Int × Int, sumK (Cyclo4.cyc4 LibInt.intR) (fun u => G ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg u))) (LL n) = sumK (Cyclo4.cyc4 LibInt.intR) G (LL n) := fun G =>
    FiniteRecChain.reindex (Cyclo4.cyc4 LibInt.intR) (LL n) (CMInert.complete_allZ (4 * n + 3 + 1) (Cyclo4.cyc4 LibInt.intR)) (fun u => (ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg u)) (fun u => (ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg u)) (fun x => by lib_ring) (fun y => by lib_ring) G
  exact ⟨(r _).trans (chi4_sum n hpr ι hi), (r _).trans (rho_sum n hpr ι hi), (r _).trans (chib_sum n hpr ι hi)⟩

theorem step_f (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (a : Zp (4 * n + 3 + 1)) (ha : a ≠ (ring (4 * n + 3 + 1)).zero) (as : List (Zp (4 * n + 3 + 1))) (A B B2 B3 Cc : Int × Int)
    (hne : ∀ c, c ≠ (ring (4 * n + 3 + 1)).zero → Nf n ι as c = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add A ((Cyclo4.cyc4 LibInt.intR).mul B (chib n ι c))) ((Cyclo4.cyc4 LibInt.intR).mul B2 (rho n ι c))) ((Cyclo4.cyc4 LibInt.intR).mul B3 (chi4 n ι c)))
    (h0 : Nf n ι as (ring (4 * n + 3 + 1)).zero = Cc) :
    (∀ c, c ≠ (ring (4 * n + 3 + 1)).zero → Nf n ι (a :: as) c = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add
        ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (Int.ofNat (4 * n + 3 + 1 + 1), 0) A) ((Cyclo4.cyc4 LibInt.intR).neg ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) (chib n ι a)) B) ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι a) B2)) ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) (chi4 n ι a)) B3)))) ((Cyclo4.cyc4 LibInt.intR).add Cc ((Cyclo4.cyc4 LibInt.intR).neg A)))
        ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul B2 (chib n ι a)) (J2 n ι)) ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul B3 (rho n ι a)) (J2 n ι))) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι a) ((Cyclo4.cyc4 LibInt.intR).add Cc ((Cyclo4.cyc4 LibInt.intR).neg A)))) (chib n ι c)))
        ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul B (chi4 n ι a)) (gconj (Jq n (chi4 n ι)))) ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul B3 (chib n ι a)) (Jq n (chi4 n ι)))) ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι a) ((Cyclo4.cyc4 LibInt.intR).add Cc ((Cyclo4.cyc4 LibInt.intR).neg A)))) (rho n ι c)))
        ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul B (rho n ι a)) (gconj (J2 n ι))) ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul B2 (chi4 n ι a)) (gconj (J2 n ι)))) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) ((Cyclo4.cyc4 LibInt.intR).add Cc ((Cyclo4.cyc4 LibInt.intR).neg A)))) (chi4 n ι c))) ∧
    Nf n ι (a :: as) (ring (4 * n + 3 + 1)).zero = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (Int.ofNat (4 * n + 3 + 1 + 1), 0) A)
      ((Cyclo4.cyc4 LibInt.intR).mul B ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) (sP n)))))
      ((Cyclo4.cyc4 LibInt.intR).mul B2 ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι a) (sP n)))) ((Cyclo4.cyc4 LibInt.intR).mul B3 ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι a) (sP n))))) ((Cyclo4.cyc4 LibInt.intR).add Cc ((Cyclo4.cyc4 LibInt.intR).neg A)) := by
  have split : ∀ c u, Nf n ι as ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg u)) = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add A ((Cyclo4.cyc4 LibInt.intR).mul B (chib n ι ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg u)))))
      ((Cyclo4.cyc4 LibInt.intR).mul B2 (rho n ι ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg u))))) ((Cyclo4.cyc4 LibInt.intR).mul B3 (chi4 n ι ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg u)))))
      ((Cyclo4.cyc4 LibInt.intR).mul (delta (Cyclo4.cyc4 LibInt.intR) u c) ((Cyclo4.cyc4 LibInt.intR).add Cc ((Cyclo4.cyc4 LibInt.intR).neg A))) := fun c u => by
    by_cases hu : u = c
    · rw [hu, show (ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg c) = (ring (4 * n + 3 + 1)).zero by lib_ring, h0, chib_zero, rho_zero, show chi4 n ι (ring (4 * n + 3 + 1)).zero = (Cyclo4.cyc4 LibInt.intR).zero from chi4_zero n ι]
      unfold delta; rw [ite_pos' _ _ rfl]; lib_ring
    · have h1 : (ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg u) ≠ (ring (4 * n + 3 + 1)).zero := fun e => hu (by calc u = (ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg u))) := by lib_ring
                                                                    _ = c := by rw [e]; lib_ring)
      rw [hne _ h1]; unfold delta; rw [ite_neg' _ _ hu]; lib_ring
  have gen : ∀ c, Nf n ι (a :: as) c = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (sumK (Cyclo4.cyc4 LibInt.intR) (wt n ι a) (LL n)) A)
      ((Cyclo4.cyc4 LibInt.intR).mul B (sumK (Cyclo4.cyc4 LibInt.intR) (fun u => (Cyclo4.cyc4 LibInt.intR).mul (wt n ι a u) (chib n ι ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg u)))) (LL n))))
      ((Cyclo4.cyc4 LibInt.intR).mul B2 (sumK (Cyclo4.cyc4 LibInt.intR) (fun u => (Cyclo4.cyc4 LibInt.intR).mul (wt n ι a u) (rho n ι ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg u)))) (LL n))))
      ((Cyclo4.cyc4 LibInt.intR).mul B3 (sumK (Cyclo4.cyc4 LibInt.intR) (fun u => (Cyclo4.cyc4 LibInt.intR).mul (wt n ι a u) (chi4 n ι ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg u)))) (LL n))))
      ((Cyclo4.cyc4 LibInt.intR).mul (wt n ι a c) ((Cyclo4.cyc4 LibInt.intR).add Cc ((Cyclo4.cyc4 LibInt.intR).neg A))) := fun c => by
    show sumK (Cyclo4.cyc4 LibInt.intR) (fun x => Nf n ι as ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg ((ring (4 * n + 3 + 1)).mul a (q4 n x))))) (LL n) = _
    rw [conv_a n hpr ι hi a ha (fun u => Nf n ι as ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg u)))]
    rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun u => by rw [split c u])]
    rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ (fun u => (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (wt n ι a u) A) ((Cyclo4.cyc4 LibInt.intR).mul B ((Cyclo4.cyc4 LibInt.intR).mul (wt n ι a u) (chib n ι ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg u))))))
        ((Cyclo4.cyc4 LibInt.intR).mul B2 ((Cyclo4.cyc4 LibInt.intR).mul (wt n ι a u) (rho n ι ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg u)))))) ((Cyclo4.cyc4 LibInt.intR).mul B3 ((Cyclo4.cyc4 LibInt.intR).mul (wt n ι a u) (chi4 n ι ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg u))))))
        ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (delta (Cyclo4.cyc4 LibInt.intR) u c) (wt n ι a u)) ((Cyclo4.cyc4 LibInt.intR).add Cc ((Cyclo4.cyc4 LibInt.intR).neg A)))) (fun u => by lib_ring)]
    rw [sumK_add, sumK_add, sumK_add, sumK_add, hq, hp, hp, hp, hq, FiniteRecChain.pick (Cyclo4.cyc4 LibInt.intR) (LL n) (CMInert.complete_allZ (4 * n + 3 + 1) (Cyclo4.cyc4 LibInt.intR)) (wt n ι a) c]
  have expand : ∀ c (ψ : Zp (4 * n + 3 + 1) → Int × Int), sumK (Cyclo4.cyc4 LibInt.intR) (fun u => (Cyclo4.cyc4 LibInt.intR).mul (wt n ι a u) (ψ ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg u)))) (LL n) =
      (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (sumK (Cyclo4.cyc4 LibInt.intR) (fun u => ψ ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg u))) (LL n))
        ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) (sumK (Cyclo4.cyc4 LibInt.intR) (fun u => (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι u) (ψ ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg u)))) (LL n))))
        ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι a) (sumK (Cyclo4.cyc4 LibInt.intR) (fun u => (Cyclo4.cyc4 LibInt.intR).mul (rho n ι u) (ψ ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg u)))) (LL n))))
        ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι a) (sumK (Cyclo4.cyc4 LibInt.intR) (fun u => (Cyclo4.cyc4 LibInt.intR).mul (chib n ι u) (ψ ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg u)))) (LL n))) := fun c ψ => by
    unfold wt
    rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ (fun u => (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (ψ ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg u))) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι u) (ψ ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg u))))))
        ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι a) ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι u) (ψ ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg u)))))) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι a) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι u) (ψ ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg u)))))) (fun u => by lib_ring),
      sumK_add, sumK_add, sumK_add, hp, hp, hp]
  constructor
  · intro c hc
    obtain ⟨sA, sR, sB⟩ := shift0 n hpr ι hi c
    have dz : delta (Cyclo4.cyc4 LibInt.intR) c (ring (4 * n + 3 + 1)).zero = (Cyclo4.cyc4 LibInt.intR).zero := ite_neg' _ _ hc
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩ := idents n hpr ι hi c
    rw [dz] at i1 i2 i9
    rw [gen c, wt_sum n hpr ι hi a, expand c (chib n ι), expand c (rho n ι), expand c (chi4 n ι), sA, sR, sB,
      PAB n hpr ι hi c hc, PRB n hpr ι hi c hc, PBB n hpr ι hi c hc, PAR n hpr ι hi c hc, PRR n hpr ι hi c hc, PBR n hpr ι hi c hc,
      PAA n hpr ι hi c hc, PRA n hpr ι hi c hc, PBA n hpr ι hi c hc, i1, i2, i3, i4, i5, i6, i7, i8, i9]
    unfold wt; lib_ring
  · obtain ⟨z1, z2, z3⟩ := ZW n hpr ι hi a
    rw [gen (ring (4 * n + 3 + 1)).zero, wt_sum n hpr ι hi a, z1, z2, z3]
    have w0 : wt n ι a (ring (4 * n + 3 + 1)).zero = (Cyclo4.cyc4 LibInt.intR).one := by
      unfold wt; rw [chib_zero, rho_zero, show chi4 n ι (ring (4 * n + 3 + 1)).zero = (Cyclo4.cyc4 LibInt.intR).zero from chi4_zero n ι]; lib_ring
    rw [w0]; lib_ring

def Sf (ι : Zp (4 * n + 3 + 1)) : List (Zp (4 * n + 3 + 1)) → (Int × Int) × (Int × Int) × (Int × Int) × (Int × Int) × (Int × Int)
  | [] => ((Cyclo4.cyc4 LibInt.intR).zero, (Cyclo4.cyc4 LibInt.intR).zero, (Cyclo4.cyc4 LibInt.intR).zero, (Cyclo4.cyc4 LibInt.intR).zero, (Cyclo4.cyc4 LibInt.intR).one)
  | a :: as =>
    let A := (Sf ι as).1
    let B := (Sf ι as).2.1
    let B2 := (Sf ι as).2.2.1
    let B3 := (Sf ι as).2.2.2.1
    let Cc := (Sf ι as).2.2.2.2
    ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (Int.ofNat (4 * n + 3 + 1 + 1), 0) A) ((Cyclo4.cyc4 LibInt.intR).neg ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) (chib n ι a)) B) ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι a) B2)) ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) (chi4 n ι a)) B3)))) ((Cyclo4.cyc4 LibInt.intR).add Cc ((Cyclo4.cyc4 LibInt.intR).neg A)),
     (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul B2 (chib n ι a)) (J2 n ι)) ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul B3 (rho n ι a)) (J2 n ι))) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι a) ((Cyclo4.cyc4 LibInt.intR).add Cc ((Cyclo4.cyc4 LibInt.intR).neg A))),
     (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul B (chi4 n ι a)) (gconj (Jq n (chi4 n ι)))) ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul B3 (chib n ι a)) (Jq n (chi4 n ι)))) ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι a) ((Cyclo4.cyc4 LibInt.intR).add Cc ((Cyclo4.cyc4 LibInt.intR).neg A))),
     (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul B (rho n ι a)) (gconj (J2 n ι))) ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul B2 (chi4 n ι a)) (gconj (J2 n ι)))) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) ((Cyclo4.cyc4 LibInt.intR).add Cc ((Cyclo4.cyc4 LibInt.intR).neg A))),
     (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (Int.ofNat (4 * n + 3 + 1 + 1), 0) A)
      ((Cyclo4.cyc4 LibInt.intR).mul B ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) (sP n)))))
      ((Cyclo4.cyc4 LibInt.intR).mul B2 ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι a) (sP n)))) ((Cyclo4.cyc4 LibInt.intR).mul B3 ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι a) (sP n))))) ((Cyclo4.cyc4 LibInt.intR).add Cc ((Cyclo4.cyc4 LibInt.intR).neg A)))

/-- **Every diagonal quartic form Σ a_i x_i⁴ over 𝔽_p** (a_i ≠ 0). -/
theorem diag_form (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) : ∀ as : List (Zp (4 * n + 3 + 1)), (∀ a, memL a as → a ≠ (ring (4 * n + 3 + 1)).zero) →
    (∀ c, c ≠ (ring (4 * n + 3 + 1)).zero → Nf n ι as c = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (Sf n ι as).1 ((Cyclo4.cyc4 LibInt.intR).mul (Sf n ι as).2.1 (chib n ι c))) ((Cyclo4.cyc4 LibInt.intR).mul (Sf n ι as).2.2.1 (rho n ι c))) ((Cyclo4.cyc4 LibInt.intR).mul (Sf n ι as).2.2.2.1 (chi4 n ι c))) ∧
    Nf n ι as (ring (4 * n + 3 + 1)).zero = (Sf n ι as).2.2.2.2
  | [], _ => by
    constructor
    · intro c hc
      show delta (Cyclo4.cyc4 LibInt.intR) c (ring (4 * n + 3 + 1)).zero = _
      unfold delta; rw [ite_neg' _ _ hc]; show (Cyclo4.cyc4 LibInt.intR).zero = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (Cyclo4.cyc4 LibInt.intR).zero ((Cyclo4.cyc4 LibInt.intR).mul (Cyclo4.cyc4 LibInt.intR).zero _)) ((Cyclo4.cyc4 LibInt.intR).mul (Cyclo4.cyc4 LibInt.intR).zero _)) ((Cyclo4.cyc4 LibInt.intR).mul (Cyclo4.cyc4 LibInt.intR).zero _); lib_ring
    · show delta (Cyclo4.cyc4 LibInt.intR) (ring (4 * n + 3 + 1)).zero (ring (4 * n + 3 + 1)).zero = (Cyclo4.cyc4 LibInt.intR).one
      unfold delta; exact ite_pos' _ _ rfl
  | a :: as, h => by
    have ih := diag_form hpr ι hi as (fun b hb => h b (Or.inr hb))
    exact step_f n hpr ι hi a (h a (Or.inl rfl)) as _ _ _ _ _ ih.1 ih.2

end QuartDiagonal
#print axioms QuartDiagonal.hp
#print axioms QuartDiagonal.hq
#print axioms QuartDiagonal.SBA
#print axioms QuartDiagonal.SAR
#print axioms QuartDiagonal.SRB
#print axioms QuartDiagonal.SBR
#print axioms QuartDiagonal.SBB
#print axioms QuartDiagonal.scale
#print axioms QuartDiagonal.hct
#print axioms QuartDiagonal.Q1c
#print axioms QuartDiagonal.Q2c
#print axioms QuartDiagonal.Q3c
#print axioms QuartDiagonal.one_minus
#print axioms QuartDiagonal.pt_vals
#print axioms QuartDiagonal.Zs
#print axioms QuartDiagonal.step
#print axioms QuartDiagonal.diagonal
#print axioms QuartDiagonal.PAA
#print axioms QuartDiagonal.PAR
#print axioms QuartDiagonal.PAB
#print axioms QuartDiagonal.PRA
#print axioms QuartDiagonal.PRR
#print axioms QuartDiagonal.PRB
#print axioms QuartDiagonal.PBA
#print axioms QuartDiagonal.PBR
#print axioms QuartDiagonal.PBB
#print axioms QuartDiagonal.conv_a
#print axioms QuartDiagonal.wt_sum
#print axioms QuartDiagonal.idents
#print axioms QuartDiagonal.ZW
#print axioms QuartDiagonal.shift0
#print axioms QuartDiagonal.step_f
#print axioms QuartDiagonal.diag_form
