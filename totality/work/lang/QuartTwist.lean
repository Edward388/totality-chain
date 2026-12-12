/-
  lang/QuartTwist — T43, cycle 238: the exact Frobenius trace of every quartic twist y² = x³ − Dx at p ≡ 1 (mod 4).

  p = 4n + 5. ρ(x(x² − D)) = χ(x²)ρ(x² − D); #{x² = u} = 1 + ρ(u) (QuartDup), ρχ = χ̄, χ̄ρ = χ, and u = Dt:
      Σ_x ρ(x³ − Dx) = χ̄(D) J(χ, ρ) + χ(D) J(χ̄, ρ),   J(χ, ρ) = χ(−1) J      (QuartDup)
      quart_twist    Σ_x ρ(x³ − Dx) = z + z̄,  z = χ̄(D) χ(−1) J          (D ≠ 0)
  so a_p(y² = x³ − Dx) = −Tr(χ̄(−D) J): the Hecke character of ℚ(i) of every quartic twist, through the primary J.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.FermatQuartic

namespace QuartTwist

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius QuartChar QuartJacobi QuartPrimary QuartDup FermatQuartic
open LibRing (castZ castN)

variable (n : Nat)

theorem chi_rho (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (x : Zp (4 * n + 3 + 1)) : (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι x) (rho n ι x) = chib n ι x := by
  rw [chib_eq n hpr ι hi]; unfold rho
  rcases ResidueCriterion.chi4_cases n ι x with e | e | e | e | e <;> rw [e] <;> rfl

theorem chib_rho (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (x : Zp (4 * n + 3 + 1)) : (Cyclo4.cyc4 LibInt.intR).mul (chib n ι x) (rho n ι x) = chi4 n ι x := by
  rw [chib_eq n hpr ι hi]; unfold rho
  rcases ResidueCriterion.chi4_cases n ι x with e | e | e | e | e <;> rw [e] <;> rfl

theorem gconj_chib (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (x : Zp (4 * n + 3 + 1)) : gconj (chib n ι x) = chi4 n ι x := by
  rw [chib_eq n hpr ι hi]; exact Prod.ext rfl (by show -(-(chi4 n ι x).2) = _; lib_int)

def Sq (D : Zp (4 * n + 3 + 1)) (ι : Zp (4 * n + 3 + 1)) : Int × Int :=
  sumK (Cyclo4.cyc4 LibInt.intR) (fun x => rho n ι ((ring (4 * n + 3 + 1)).mul x ((ring (4 * n + 3 + 1)).add ((ring (4 * n + 3 + 1)).mul x x) ((ring (4 * n + 3 + 1)).neg D)))) (LL n)

/-- J(χ, ρ) = Σ_t χ(t) ρ(1 − t). -/
def Jcr (ι : Zp (4 * n + 3 + 1)) : Int × Int := sumK (Cyclo4.cyc4 LibInt.intR) (fun t => (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι t) (rho n ι (om n t))) (LL n)

theorem Jcr_eq (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) : Jcr n ι = (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) (Jq n (chi4 n ι)) := by
  have hs : (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) = (Cyclo4.cyc4 LibInt.intR).one := by
    rw [← chi4_mul n hpr ι hi, show (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) = (ring (4 * n + 3 + 1)).one by lib_ring]; exact chi_one n hpr ι hi
  have e1 : Jcr n ι = J2 n ι := by
    unfold Jcr J2
    rw [← FermatQuartic.refl_om n (fun t => (Cyclo4.cyc4 LibInt.intR).mul (rho n ι t) (chi4 n ι (om n t)))]
    exact sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun t => by show _ = (Cyclo4.cyc4 LibInt.intR).mul (rho n ι (om n t)) (chi4 n ι (om n (om n t))); rw [om_om]; exact (Cyclo4.cyc4 LibInt.intR).mul_comm _ _) _
  rw [e1, QuartDup.quart_dup n hpr ι hi]
  calc J2 n ι = (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one))) (J2 n ι) := by rw [hs]; lib_ring
    _ = _ := by lib_ring

/-- **The quartic twists**: Σ_x ρ(x³ − Dx) = z + z̄, z = χ̄(D) χ(−1) J. -/
theorem quart_twist (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (D : Zp (4 * n + 3 + 1)) (hD : D ≠ (ring (4 * n + 3 + 1)).zero) :
    Sq n D ι = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι D) (Jcr n ι)) (gconj ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι D) (Jcr n ι))) := by
  unfold Sq
  -- ρ(x(x² − D)) = h(x²)
  rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ (fun x => (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).mul x x)) (rho n ι ((ring (4 * n + 3 + 1)).add ((ring (4 * n + 3 + 1)).mul x x) ((ring (4 * n + 3 + 1)).neg D)))) (fun x => by
    rw [rho_mul n hpr ι hi]; unfold rho; rw [chi4_mul n hpr ι hi])]
  -- Σ_x h(x²) = Σ_u (1 + ρ(u)) h(u)
  have eB : sumK (Cyclo4.cyc4 LibInt.intR) (fun x => (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).mul x x)) (rho n ι ((ring (4 * n + 3 + 1)).add ((ring (4 * n + 3 + 1)).mul x x) ((ring (4 * n + 3 + 1)).neg D)))) (LL n)
      = sumK (Cyclo4.cyc4 LibInt.intR) (fun u => (Cyclo4.cyc4 LibInt.intR).mul (sumK (Cyclo4.cyc4 LibInt.intR) (fun s => delta (Cyclo4.cyc4 LibInt.intR) ((ring (4 * n + 3 + 1)).mul s s) u) (LL n)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι u) (rho n ι ((ring (4 * n + 3 + 1)).add u ((ring (4 * n + 3 + 1)).neg D))))) (LL n) := by
    rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ (fun s => sumK (Cyclo4.cyc4 LibInt.intR) (fun u => (Cyclo4.cyc4 LibInt.intR).mul (delta (Cyclo4.cyc4 LibInt.intR) u ((ring (4 * n + 3 + 1)).mul s s)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι u) (rho n ι ((ring (4 * n + 3 + 1)).add u ((ring (4 * n + 3 + 1)).neg D))))) (LL n))
      (fun s => (FiniteRecChain.pick (Cyclo4.cyc4 LibInt.intR) (LL n) (CMInert.complete_allZ (4 * n + 3 + 1) (Cyclo4.cyc4 LibInt.intR)) (fun u => (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι u) (rho n ι ((ring (4 * n + 3 + 1)).add u ((ring (4 * n + 3 + 1)).neg D)))) _).symm), sumK_swap]
    exact sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun u => by
      rw [sumK_mul]; exact sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun s => by rw [delta_symm]) _) _
  rw [eB, sumK_ext (Cyclo4.cyc4 LibInt.intR) _ (fun u => (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι u) (rho n ι ((ring (4 * n + 3 + 1)).add u ((ring (4 * n + 3 + 1)).neg D)))) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι u) (rho n ι ((ring (4 * n + 3 + 1)).add u ((ring (4 * n + 3 + 1)).neg D)))))
    (fun u => by rw [QuartDup.sq_count n hpr ι hi, ← chi_rho n hpr ι hi]; lib_ring), sumK_add]
  have scale : ∀ F : Zp (4 * n + 3 + 1) → Int × Int, sumK (Cyclo4.cyc4 LibInt.intR) F (LL n) = sumK (Cyclo4.cyc4 LibInt.intR) (fun t => F ((ring (4 * n + 3 + 1)).mul D t)) (LL n) := fun F =>
    (CharSumGen.sum_scale (Cyclo4.cyc4 LibInt.intR) (4 * n + 2) hpr F D hD).symm
  have hsub : ∀ t, (ring (4 * n + 3 + 1)).add ((ring (4 * n + 3 + 1)).mul D t) ((ring (4 * n + 3 + 1)).neg D) = (ring (4 * n + 3 + 1)).mul D ((ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (om n t)) := fun t => by unfold om; lib_ring
  have S1 : sumK (Cyclo4.cyc4 LibInt.intR) (fun u => (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι u) (rho n ι ((ring (4 * n + 3 + 1)).add u ((ring (4 * n + 3 + 1)).neg D)))) (LL n) = (Cyclo4.cyc4 LibInt.intR).mul (chib n ι D) (Jcr n ι) := by
    rw [scale, Jcr, mul_sumK]
    exact sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun t => by
      rw [hsub, chi4_mul n hpr ι hi, rho_mul n hpr ι hi, rho_mul n hpr ι hi, rho_neg1 n hpr ι hi, ← chi_rho n hpr ι hi D]; lib_ring) _
  have S2 : sumK (Cyclo4.cyc4 LibInt.intR) (fun u => (Cyclo4.cyc4 LibInt.intR).mul (chib n ι u) (rho n ι ((ring (4 * n + 3 + 1)).add u ((ring (4 * n + 3 + 1)).neg D)))) (LL n) = (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι D) (gconj (Jcr n ι)) := by
    rw [scale, Jcr, gconj_sum, mul_sumK]
    exact sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun t => by
      rw [hsub, chib_mul n hpr ι hi, rho_mul n hpr ι hi, rho_mul n hpr ι hi, rho_neg1 n hpr ι hi, ← chib_rho n hpr ι hi D,
        gconj_mul, FermatQuartic.gconj_rho n hpr ι hi, ← chib_eq n hpr ι hi]; lib_ring) _
  rw [S1, S2, gconj_mul, gconj_chib n hpr ι hi]

end QuartTwist
#print axioms QuartTwist.chi_rho
#print axioms QuartTwist.chib_rho
#print axioms QuartTwist.gconj_chib
#print axioms QuartTwist.Jcr_eq
#print axioms QuartTwist.quart_twist
