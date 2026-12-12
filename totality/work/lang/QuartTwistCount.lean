/-
  lang/QuartTwistCount — T43, cycle 247: the quartic twists x⁴ + y⁴ = c over 𝔽_p, p ≡ 1 (mod 4).

  #{x⁴ + y⁴ = c} = Σ_a N(a)N(c − a), N = 1 + χ + ρ + χ̄; with a = ct the sixteen sums of FermatQuartic get the factors χ^{r+s}(c):
      quart_twist_count   #{x⁴ + y⁴ = c} = p − 1 − 2χ(−1) + ρ(c)(J + J̄) + 2(χ̄(c)K + χ(c)K̄),   K = J(ρ, χ) = χ(−1)J   (c ≠ 0)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.QuartCyclo
import lang.QuartTwist
import lang.StrictHasse

namespace QuartTwistCount

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius QuartChar QuartJacobi QuartPrimary QuartDup FermatQuartic QuartTwist
open LibRing (castZ castN)

variable (n : Nat)

def Fqc (c : Zp (4 * n + 3 + 1)) : Int × Int := sumK (Cyclo4.cyc4 LibInt.intR) (fun x => sumK (Cyclo4.cyc4 LibInt.intR) (fun y => delta (Cyclo4.cyc4 LibInt.intR) ((ring (4 * n + 3 + 1)).add (q4 n x) (q4 n y)) c) (LL n)) (LL n)

theorem step1c (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (c x : Zp (4 * n + 3 + 1)) :
    sumK (Cyclo4.cyc4 LibInt.intR) (fun y => delta (Cyclo4.cyc4 LibInt.intR) ((ring (4 * n + 3 + 1)).add (q4 n x) (q4 n y)) c) (LL n) = g4 n ι ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg (q4 n x))) := by
  rw [← q4_count n hpr ι hi]
  exact sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun y => by
    unfold delta
    by_cases h : (ring (4 * n + 3 + 1)).add (q4 n x) (q4 n y) = c
    · rw [ite_pos' _ _ h, ite_pos' _ _ (by rw [← h]; lib_ring)]
    · rw [ite_neg' _ _ h, ite_neg' _ _ (fun e => h (by rw [e]; lib_ring))]) _

theorem vals (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (c : Zp (4 * n + 3 + 1)) (hc : c ≠ (ring (4 * n + 3 + 1)).zero) :
    (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι c) (chib n ι c) = (Cyclo4.cyc4 LibInt.intR).one ∧ (Cyclo4.cyc4 LibInt.intR).mul (chib n ι c) (chib n ι c) = rho n ι c ∧ (Cyclo4.cyc4 LibInt.intR).mul (rho n ι c) (rho n ι c) = (Cyclo4.cyc4 LibInt.intR).one := by
  rw [chib_eq n hpr ι hi]; unfold rho
  rcases ResidueCriterion.chi4_cases n ι c with e | e | e | e | e
  · exact absurd e (chi4_ne n hpr ι hi c hc)
  all_goals (rw [e]; exact ⟨rfl, rfl, rfl⟩)

/-- **#{x⁴ + y⁴ = c}.** -/
theorem quart_twist_count (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (c : Zp (4 * n + 3 + 1)) (hc : c ≠ (ring (4 * n + 3 + 1)).zero) :
    Fqc n c = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (Int.ofNat (4 * n + 3 + 1 + 1), 0) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one))
      ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι c) ((Cyclo4.cyc4 LibInt.intR).add (Jq n (chi4 n ι)) (gconj (Jq n (chi4 n ι))))))
      ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one))))
      ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι c) (J2 n ι)) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι c) (J2 n ι))) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι c) (gconj (J2 n ι))) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι c) (gconj (J2 n ι))))) := by
  unfold Fqc
  rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun x => step1c n hpr ι hi c x), FermatQuartic.step2 n hpr ι hi (fun a => g4 n ι ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg a)))]
  have scale : ∀ F : Zp (4 * n + 3 + 1) → Int × Int, sumK (Cyclo4.cyc4 LibInt.intR) F (LL n) = sumK (Cyclo4.cyc4 LibInt.intR) (fun t => F ((ring (4 * n + 3 + 1)).mul c t)) (LL n) := fun F =>
    (CharSumGen.sum_scale (Cyclo4.cyc4 LibInt.intR) (4 * n + 2) hpr F c hc).symm
  rw [scale]
  have hct : ∀ t, (ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg ((ring (4 * n + 3 + 1)).mul c t)) = (ring (4 * n + 3 + 1)).mul c (om n t) := fun t => by unfold om; lib_ring
  have hexp : ∀ t, (Cyclo4.cyc4 LibInt.intR).mul (g4 n ι ((ring (4 * n + 3 + 1)).mul c t)) (g4 n ι ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg ((ring (4 * n + 3 + 1)).mul c t))))
      = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (Cyclo4.cyc4 LibInt.intR).one
        ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι c) (chi4 n ι (om n t))) ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι c) (rho n ι (om n t)))) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι c) (chib n ι (om n t)))))
        ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι c) (chi4 n ι t)) ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι c) (rho n ι t))) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι c) (chib n ι t))))
        ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι c) (chi4 n ι c)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι t) (chi4 n ι (om n t)))))
        ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι c) (rho n ι c)) ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι t) (rho n ι (om n t)))))
        ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι c) (chib n ι c)) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι t) (chib n ι (om n t)))))
        ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι c) (chib n ι c)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι t) (chib n ι (om n t)))) ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι c) (chib n ι c)) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι t) (chi4 n ι (om n t))))))
        ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι c) (rho n ι c)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι t) (rho n ι (om n t)))) ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι c) (rho n ι c)) ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι t) (chi4 n ι (om n t))))))
        ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι c) (rho n ι c)) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι t) (rho n ι (om n t)))) ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι c) (rho n ι c)) ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι t) (chib n ι (om n t))))) := fun t => by
    rw [hct]; unfold g4
    rw [chi4_mul n hpr ι hi, chi4_mul n hpr ι hi, rho_mul n hpr ι hi, rho_mul n hpr ι hi, chib_mul n hpr ι hi, chib_mul n hpr ι hi]; lib_ring
  rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ hexp]
  repeat rw [sumK_add]
  have hp : ∀ (k : Int × Int) (f : Zp (4 * n + 3 + 1) → Int × Int), sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul k (f a)) (LL n) = (Cyclo4.cyc4 LibInt.intR).mul k (sumK (Cyclo4.cyc4 LibInt.intR) f (LL n)) := fun k f => (mul_sumK (Cyclo4.cyc4 LibInt.intR) k f (LL n)).symm
  have T1 : sumK (Cyclo4.cyc4 LibInt.intR) (fun _ : Zp (4 * n + 3 + 1) => (Cyclo4.cyc4 LibInt.intR).one) (LL n) = (Int.ofNat (4 * n + 3 + 1 + 1), 0) := sum_oneq n _
  have SA : sumK (Cyclo4.cyc4 LibInt.intR) (chi4 n ι) (LL n) = (Cyclo4.cyc4 LibInt.intR).zero := chi4_sum n hpr ι hi
  have SR : sumK (Cyclo4.cyc4 LibInt.intR) (rho n ι) (LL n) = (Cyclo4.cyc4 LibInt.intR).zero := rho_sum n hpr ι hi
  have SB : sumK (Cyclo4.cyc4 LibInt.intR) (chib n ι) (LL n) = (Cyclo4.cyc4 LibInt.intR).zero := chib_sum n hpr ι hi
  have SAB := FermatQuartic.T13 n hpr ι hi
  have SBA : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) (chi4 n ι (om n a))) (LL n) = (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one) := by
    rw [← SAB, ← refl_om n]; exact sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun a => by rw [om_om]; exact (Cyclo4.cyc4 LibInt.intR).mul_comm _ _) _
  have SAR : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι a) (rho n ι (om n a))) (LL n) = J2 n ι := by
    rw [← refl_om n]; exact sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun a => by rw [om_om]; exact (Cyclo4.cyc4 LibInt.intR).mul_comm _ _) _
  have SRB : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (rho n ι a) (chib n ι (om n a))) (LL n) = gconj (J2 n ι) := by
    unfold J2; rw [gconj_sum]
    exact sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun a => by rw [gconj_mul, gconj_rho n hpr ι hi, chib_eq n hpr ι hi]) _
  have SBR : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) (rho n ι (om n a))) (LL n) = gconj (J2 n ι) := by
    rw [← SRB, ← refl_om n]; exact sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun a => by rw [om_om]; exact (Cyclo4.cyc4 LibInt.intR).mul_comm _ _) _
  rw [T1]
  repeat rw [hp]
  rw [refl_om n (chi4 n ι), refl_om n (rho n ι), refl_om n (chib n ι), SA, SR, SB,
    show sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι a) (chi4 n ι (om n a))) (LL n) = Jq n (chi4 n ι) from rfl, J_rho n hpr ι hi,
    show sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) (chib n ι (om n a))) (LL n) = gconj (Jq n (chi4 n ι)) by rw [← Jb_conj n hpr ι hi]; rfl,
    SAB, SBA, SAR, show sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (rho n ι a) (chi4 n ι (om n a))) (LL n) = J2 n ι from rfl, SBR, SRB]
  obtain ⟨v1, v2, v3⟩ := vals n hpr ι hi c hc
  rw [show (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι c) (chi4 n ι c) = rho n ι c from rfl, v1, v2, v3, chi_rho n hpr ι hi c, chib_rho n hpr ι hi c]
  lib_ring

theorem norm_mul4 (u v : Int × Int) : ((Cyclo4.cyc4 LibInt.intR).mul u v).1 * ((Cyclo4.cyc4 LibInt.intR).mul u v).1 + ((Cyclo4.cyc4 LibInt.intR).mul u v).2 * ((Cyclo4.cyc4 LibInt.intR).mul u v).2 = (u.1 * u.1 + u.2 * u.2) * (v.1 * v.1 + v.2 * v.2) := by
  show (u.1 * v.1 + -(u.2 * v.2)) * (u.1 * v.1 + -(u.2 * v.2)) + (u.1 * v.2 + u.2 * v.1) * (u.1 * v.2 + u.2 * v.1) = _
  lib_int

theorem unit_norm (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (x : Zp (4 * n + 3 + 1)) (hx : x ≠ (ring (4 * n + 3 + 1)).zero) :
    (chib n ι x).1 * (chib n ι x).1 + (chib n ι x).2 * (chib n ι x).2 = 1 ∧ (chi4 n ι x).1 * (chi4 n ι x).1 + (chi4 n ι x).2 * (chi4 n ι x).2 = 1 := by
  rw [chib_eq n hpr ι hi]
  rcases ResidueCriterion.chi4_cases n ι x with e | e | e | e | e
  · exact absurd e (chi4_ne n hpr ι hi x hx)
  all_goals (rw [e]; exact ⟨rfl, rfl⟩)

/-- **Hasse's bound for every quartic twist** y² = x³ − Dx: (Σ_x ρ(x³ − Dx))₁² ≤ 4p. -/
theorem quart_twist_hasse (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (D : Zp (4 * n + 3 + 1)) (hD : D ≠ (ring (4 * n + 3 + 1)).zero) :
    ∃ s : Nat, (Sq n D ι).1 * (Sq n D ι).1 + Int.ofNat s = 4 * Int.ofNat (4 * n + 3 + 1 + 1) := by
  rw [quart_twist n hpr ι hi D hD, Jcr_eq n hpr ι hi]
  have hN := quart_norm n hpr ι hi
  have m1 : (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one ≠ (ring (4 * n + 3 + 1)).zero := fun e => PowerSum.one_ne_zero' (4 * n + 3) (by
    calc (ring (4 * n + 3 + 1)).one = (ring (4 * n + 3 + 1)).neg ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) := by lib_ring
      _ = (ring (4 * n + 3 + 1)).zero := by rw [e]; lib_ring)
  have h1 := (unit_norm n hpr ι hi D hD).1
  have h2 := (unit_norm n hpr ι hi _ m1).2
  have hm := norm_mul4 (chib n ι D) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) (Jq n (chi4 n ι)))
  rw [norm_mul4 (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) (Jq n (chi4 n ι)), h1, h2, hN] at hm
  generalize (Cyclo4.cyc4 LibInt.intR).mul (chib n ι D) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) (Jq n (chi4 n ι))) = z at hm ⊢
  match StrictHasse.sq_nat z.2 with
  | ⟨k, hk⟩ =>
    refine ⟨4 * (k * k), ?_⟩
    have e1 : Int.ofNat (4 * (k * k)) = 4 * (z.2 * z.2) := by rw [hk]; rfl
    rw [e1, show 4 * Int.ofNat (4 * n + 3 + 1 + 1) = 4 * (1 * (1 * Int.ofNat (4 * n + 3 + 1 + 1))) by lib_int, ← hm]
    show (z.1 + z.1) * (z.1 + z.1) + 4 * (z.2 * z.2) = 4 * (z.1 * z.1 + z.2 * z.2)
    lib_int

theorem J2_eq' (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) : J2 n ι = (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) (Jq n (chi4 n ι)) := by
  have hs : (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) = (Cyclo4.cyc4 LibInt.intR).one := by
    rw [← chi4_mul n hpr ι hi, show (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) = (ring (4 * n + 3 + 1)).one by lib_ring]; exact chi_one n hpr ι hi
  rw [QuartDup.quart_dup n hpr ι hi]
  calc J2 n ι = (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one))) (J2 n ι) := by rw [hs]; lib_ring
    _ = _ := by lib_ring

/-- **Weil's bound for the quartic twists** x⁴ + y⁴ = c (genus 3): (# − (p − 1 − 2χ(−1)))² ≤ 36p. -/
theorem quart_twist_weil (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (c : Zp (4 * n + 3 + 1)) (hc : c ≠ (ring (4 * n + 3 + 1)).zero) :
    ∃ s : Nat, ((Fqc n c).1 + -(Int.ofNat (4 * n + 3 + 1 + 1)) + 1 + 2 * (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)).1) * ((Fqc n c).1 + -(Int.ofNat (4 * n + 3 + 1 + 1)) + 1 + 2 * (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)).1)
      + Int.ofNat s = 36 * Int.ofNat (4 * n + 3 + 1 + 1) := by
  have m1 : (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one ≠ (ring (4 * n + 3 + 1)).zero := fun e => PowerSum.one_ne_zero' (4 * n + 3) (by
    calc (ring (4 * n + 3 + 1)).one = (ring (4 * n + 3 + 1)).neg ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) := by lib_ring
      _ = (ring (4 * n + 3 + 1)).zero := by rw [e]; lib_ring)
  rw [quart_twist_count n hpr ι hi c hc, J2_eq' n hpr ι hi]
  have hN := quart_norm n hpr ι hi
  have hz : ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι c) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) (Jq n (chi4 n ι)))).1 * ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι c) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) (Jq n (chi4 n ι)))).1
      + ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι c) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) (Jq n (chi4 n ι)))).2 * ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι c) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) (Jq n (chi4 n ι)))).2
      = Int.ofNat (4 * n + 3 + 1 + 1) := by
    rw [norm_mul4, norm_mul4, (unit_norm n hpr ι hi c hc).1, (unit_norm n hpr ι hi _ m1).2, hN]; lib_int
  have hgc : (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι c) (gconj ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) (Jq n (chi4 n ι)))) = gconj ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι c) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) (Jq n (chi4 n ι)))) := by
    rw [gconj_mul (chib n ι c), QuartTwist.gconj_chib n hpr ι hi c]
  rw [hgc]
  have hr := QuartPrimary.rho_real n hpr ι hi c hc
  generalize (Cyclo4.cyc4 LibInt.intR).mul (chib n ι c) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) (Jq n (chi4 n ι))) = z at hz ⊢
  generalize Jq n (chi4 n ι) = Jv at hN ⊢
  generalize Int.ofNat (4 * n + 3 + 1 + 1) = P at hN hz ⊢
  match Jv, z, hN, hz with
  | (a, b), (z1, z2), hN, hz =>
  have hN' : a * a + b * b = P := hN
  have hz' : z1 * z1 + z2 * z2 = P := hz
  have pa : ∀ u v : Int × Int, ((Cyclo4.cyc4 LibInt.intR).add u v).1 = u.1 + v.1 := fun _ _ => rfl
  have pm : ∀ u v : Int × Int, ((Cyclo4.cyc4 LibInt.intR).mul u v).1 = u.1 * v.1 + -(u.2 * v.2) := fun _ _ => rfl
  have pn : ∀ u : Int × Int, ((Cyclo4.cyc4 LibInt.intR).neg u).1 = -u.1 := fun _ => rfl
  have pn2 : ∀ u : Int × Int, ((Cyclo4.cyc4 LibInt.intR).neg u).2 = -u.2 := fun _ => rfl
  have pg : ∀ u : Int × Int, (gconj u).1 = u.1 := fun _ => rfl
  have pg2 : ∀ u : Int × Int, (gconj u).2 = -u.2 := fun _ => rfl
  have pa2 : ∀ u v : Int × Int, ((Cyclo4.cyc4 LibInt.intR).add u v).2 = u.2 + v.2 := fun _ _ => rfl
  have pf : ∀ x y : Int, (x, y).1 = x := fun _ _ => rfl
  have ps : ∀ x y : Int, (x, y).2 = y := fun _ _ => rfl
  have o1 : ((Cyclo4.cyc4 LibInt.intR).one).1 = 1 := rfl
  have o2 : ((Cyclo4.cyc4 LibInt.intR).one).2 = 0 := rfl
  have e36 : 36 * P = 12 * (a * a + b * b) + 24 * (z1 * z1 + z2 * z2) := by rw [hN', hz']; lib_int
  rw [e36]
  repeat (first | rw [pa] | rw [pm] | rw [pn] | rw [pg] | rw [pg2] | rw [pn2] | rw [pa2])
  rcases hr with e | e <;> rw [e] <;> rcases FermatQuartic.m1_real n hpr ι hi with f | f <;> rw [f] <;>
    (repeat rw [o1]) <;> (repeat rw [o2]) <;> (repeat rw [pf]) <;> (repeat rw [ps])
  · match StrictHasse.sq_nat (a + -z1), StrictHasse.sq_nat b, StrictHasse.sq_nat z2 with
    | ⟨u, hu⟩, ⟨v, hv⟩, ⟨w', hw'⟩ =>
      refine ⟨8 * (u * u) + 12 * (v * v) + 24 * (w' * w'), ?_⟩
      rw [show Int.ofNat (8 * (u * u) + 12 * (v * v) + 24 * (w' * w')) = 8 * ((a + -z1) * (a + -z1)) + 12 * (b * b) + 24 * (z2 * z2) by rw [hu, hv, hw']; rfl]
      lib_int
  · match StrictHasse.sq_nat (a + -z1), StrictHasse.sq_nat b, StrictHasse.sq_nat z2 with
    | ⟨u, hu⟩, ⟨v, hv⟩, ⟨w', hw'⟩ =>
      refine ⟨8 * (u * u) + 12 * (v * v) + 24 * (w' * w'), ?_⟩
      rw [show Int.ofNat (8 * (u * u) + 12 * (v * v) + 24 * (w' * w')) = 8 * ((a + -z1) * (a + -z1)) + 12 * (b * b) + 24 * (z2 * z2) by rw [hu, hv, hw']; rfl]
      lib_int
  · match StrictHasse.sq_nat (a + z1), StrictHasse.sq_nat b, StrictHasse.sq_nat z2 with
    | ⟨u, hu⟩, ⟨v, hv⟩, ⟨w', hw'⟩ =>
      refine ⟨8 * (u * u) + 12 * (v * v) + 24 * (w' * w'), ?_⟩
      rw [show Int.ofNat (8 * (u * u) + 12 * (v * v) + 24 * (w' * w')) = 8 * ((a + z1) * (a + z1)) + 12 * (b * b) + 24 * (z2 * z2) by rw [hu, hv, hw']; rfl]
      lib_int
  · match StrictHasse.sq_nat (a + z1), StrictHasse.sq_nat b, StrictHasse.sq_nat z2 with
    | ⟨u, hu⟩, ⟨v, hv⟩, ⟨w', hw'⟩ =>
      refine ⟨8 * (u * u) + 12 * (v * v) + 24 * (w' * w'), ?_⟩
      rw [show Int.ofNat (8 * (u * u) + 12 * (v * v) + 24 * (w' * w')) = 8 * ((a + z1) * (a + z1)) + 12 * (b * b) + 24 * (z2 * z2) by rw [hu, hv, hw']; rfl]
      lib_int

/-- **The quartic twists of the Fermat quartic**: χ(v) = i, ρ(v) = −1 ⇒ Σ_{k=0}^{3} #(x⁴ + y⁴ = v^k c) = 4(p − 1) − 8χ(−1). -/
theorem fermat4_twist_sum (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (c v : Zp (4 * n + 3 + 1)) (hc : c ≠ (ring (4 * n + 3 + 1)).zero)
    (hv0 : v ≠ (ring (4 * n + 3 + 1)).zero) (hv : chi4 n ι v = (((0 : Int), (1 : Int)))) (hr : rho n ι v = (((-1 : Int)), ((0 : Int)))) :
    (Cyclo4.cyc4 LibInt.intR).add (Fqc n (c)) ((Cyclo4.cyc4 LibInt.intR).add (Fqc n ((ring (4 * n + 3 + 1)).mul v (c))) ((Cyclo4.cyc4 LibInt.intR).add (Fqc n ((ring (4 * n + 3 + 1)).mul v ((ring (4 * n + 3 + 1)).mul v (c)))) (Fqc n ((ring (4 * n + 3 + 1)).mul v ((ring (4 * n + 3 + 1)).mul v ((ring (4 * n + 3 + 1)).mul v (c))))))) = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (Int.ofNat (4 * n + 3 + 1 + 1), 0) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)))) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (Int.ofNat (4 * n + 3 + 1 + 1), 0) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)))) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (Int.ofNat (4 * n + 3 + 1 + 1), 0) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)))) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (Int.ofNat (4 * n + 3 + 1 + 1), 0) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)))))) := by
  have nz : ∀ x y : Zp (4 * n + 3 + 1), x ≠ (ring (4 * n + 3 + 1)).zero → y ≠ (ring (4 * n + 3 + 1)).zero → (ring (4 * n + 3 + 1)).mul x y ≠ (ring (4 * n + 3 + 1)).zero := fun x y hx hy e => by
    cases nozd (4 * n + 3) hpr _ _ e with
    | inl h => exact hx h
    | inr h => exact hy h
  have n0 := hc
  have n1 : (ring (4 * n + 3 + 1)).mul v (c) ≠ (ring (4 * n + 3 + 1)).zero := nz _ _ hv0 n0
  have n2 : (ring (4 * n + 3 + 1)).mul v ((ring (4 * n + 3 + 1)).mul v (c)) ≠ (ring (4 * n + 3 + 1)).zero := nz _ _ hv0 n1
  have n3 : (ring (4 * n + 3 + 1)).mul v ((ring (4 * n + 3 + 1)).mul v ((ring (4 * n + 3 + 1)).mul v (c))) ≠ (ring (4 * n + 3 + 1)).zero := nz _ _ hv0 n2
  rw [quart_twist_count n hpr ι hi _ n0, quart_twist_count n hpr ι hi _ n1, quart_twist_count n hpr ι hi _ n2, quart_twist_count n hpr ι hi _ n3]
  have hcv : ∀ E : Zp (4 * n + 3 + 1), chi4 n ι ((ring (4 * n + 3 + 1)).mul v E) = (Cyclo4.cyc4 LibInt.intR).mul (((0 : Int), (1 : Int))) (chi4 n ι E) := fun E => by rw [chi4_mul n hpr ι hi, hv]
  have hbv : ∀ E : Zp (4 * n + 3 + 1), chib n ι ((ring (4 * n + 3 + 1)).mul v E) = (Cyclo4.cyc4 LibInt.intR).mul (((0 : Int)), ((-1 : Int))) (chib n ι E) := fun E => by
    rw [chib_mul n hpr ι hi, chib_eq n hpr ι hi v, hv]; rfl
  have hρ : ∀ E : Zp (4 * n + 3 + 1), rho n ι ((ring (4 * n + 3 + 1)).mul v E) = (Cyclo4.cyc4 LibInt.intR).mul (((-1 : Int)), ((0 : Int))) (rho n ι E) := fun E => by rw [rho_mul n hpr ι hi, hr]
  repeat rw [hcv]
  repeat rw [hbv]
  repeat rw [hρ]
  generalize chi4 n ι c = t
  generalize chib n ι c = tb
  generalize rho n ι c = r
  have E1 : (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).one) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (((-1 : Int)), ((0 : Int))) ((Cyclo4.cyc4 LibInt.intR).one)) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (((-1 : Int)), ((0 : Int))) ((Cyclo4.cyc4 LibInt.intR).mul (((-1 : Int)), ((0 : Int))) ((Cyclo4.cyc4 LibInt.intR).one))) ((Cyclo4.cyc4 LibInt.intR).mul (((-1 : Int)), ((0 : Int))) ((Cyclo4.cyc4 LibInt.intR).mul (((-1 : Int)), ((0 : Int))) ((Cyclo4.cyc4 LibInt.intR).mul (((-1 : Int)), ((0 : Int))) ((Cyclo4.cyc4 LibInt.intR).one)))))) = (Cyclo4.cyc4 LibInt.intR).zero := rfl
  have E2 : (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).one) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (((0 : Int), (1 : Int))) ((Cyclo4.cyc4 LibInt.intR).one)) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (((0 : Int), (1 : Int))) ((Cyclo4.cyc4 LibInt.intR).mul (((0 : Int), (1 : Int))) ((Cyclo4.cyc4 LibInt.intR).one))) ((Cyclo4.cyc4 LibInt.intR).mul (((0 : Int), (1 : Int))) ((Cyclo4.cyc4 LibInt.intR).mul (((0 : Int), (1 : Int))) ((Cyclo4.cyc4 LibInt.intR).mul (((0 : Int), (1 : Int))) ((Cyclo4.cyc4 LibInt.intR).one)))))) = (Cyclo4.cyc4 LibInt.intR).zero := rfl
  have E3 : (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).one) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (((0 : Int)), ((-1 : Int))) ((Cyclo4.cyc4 LibInt.intR).one)) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (((0 : Int)), ((-1 : Int))) ((Cyclo4.cyc4 LibInt.intR).mul (((0 : Int)), ((-1 : Int))) ((Cyclo4.cyc4 LibInt.intR).one))) ((Cyclo4.cyc4 LibInt.intR).mul (((0 : Int)), ((-1 : Int))) ((Cyclo4.cyc4 LibInt.intR).mul (((0 : Int)), ((-1 : Int))) ((Cyclo4.cyc4 LibInt.intR).mul (((0 : Int)), ((-1 : Int))) ((Cyclo4.cyc4 LibInt.intR).one)))))) = (Cyclo4.cyc4 LibInt.intR).zero := rfl
  calc _ = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (Int.ofNat (4 * n + 3 + 1 + 1), 0) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)))) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (Int.ofNat (4 * n + 3 + 1 + 1), 0) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)))) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (Int.ofNat (4 * n + 3 + 1 + 1), 0) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)))) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (Int.ofNat (4 * n + 3 + 1 + 1), 0) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one))))))) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul r ((Cyclo4.cyc4 LibInt.intR).add (Jq n (chi4 n ι)) (gconj (Jq n (chi4 n ι))))) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).one) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (((-1 : Int)), ((0 : Int))) ((Cyclo4.cyc4 LibInt.intR).one)) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (((-1 : Int)), ((0 : Int))) ((Cyclo4.cyc4 LibInt.intR).mul (((-1 : Int)), ((0 : Int))) ((Cyclo4.cyc4 LibInt.intR).one))) ((Cyclo4.cyc4 LibInt.intR).mul (((-1 : Int)), ((0 : Int))) ((Cyclo4.cyc4 LibInt.intR).mul (((-1 : Int)), ((0 : Int))) ((Cyclo4.cyc4 LibInt.intR).mul (((-1 : Int)), ((0 : Int))) ((Cyclo4.cyc4 LibInt.intR).one))))))))
          ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul tb ((Cyclo4.cyc4 LibInt.intR).add (J2 n ι) (J2 n ι))) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).one) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (((0 : Int)), ((-1 : Int))) ((Cyclo4.cyc4 LibInt.intR).one)) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (((0 : Int)), ((-1 : Int))) ((Cyclo4.cyc4 LibInt.intR).mul (((0 : Int)), ((-1 : Int))) ((Cyclo4.cyc4 LibInt.intR).one))) ((Cyclo4.cyc4 LibInt.intR).mul (((0 : Int)), ((-1 : Int))) ((Cyclo4.cyc4 LibInt.intR).mul (((0 : Int)), ((-1 : Int))) ((Cyclo4.cyc4 LibInt.intR).mul (((0 : Int)), ((-1 : Int))) ((Cyclo4.cyc4 LibInt.intR).one)))))))) ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul t ((Cyclo4.cyc4 LibInt.intR).add (gconj (J2 n ι)) (gconj (J2 n ι)))) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).one) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (((0 : Int), (1 : Int))) ((Cyclo4.cyc4 LibInt.intR).one)) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (((0 : Int), (1 : Int))) ((Cyclo4.cyc4 LibInt.intR).mul (((0 : Int), (1 : Int))) ((Cyclo4.cyc4 LibInt.intR).one))) ((Cyclo4.cyc4 LibInt.intR).mul (((0 : Int), (1 : Int))) ((Cyclo4.cyc4 LibInt.intR).mul (((0 : Int), (1 : Int))) ((Cyclo4.cyc4 LibInt.intR).mul (((0 : Int), (1 : Int))) ((Cyclo4.cyc4 LibInt.intR).one)))))))))) := by
        generalize (((0 : Int), (1 : Int))) = a; generalize (((-1 : Int)), ((0 : Int))) = b; generalize (((0 : Int)), ((-1 : Int))) = d; lib_ring
    _ = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (Int.ofNat (4 * n + 3 + 1 + 1), 0) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)))) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (Int.ofNat (4 * n + 3 + 1 + 1), 0) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)))) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (Int.ofNat (4 * n + 3 + 1 + 1), 0) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)))) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (Int.ofNat (4 * n + 3 + 1 + 1), 0) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)))))) := by rw [E1, E2, E3]; lib_ring

end QuartTwistCount
#print axioms QuartTwistCount.step1c
#print axioms QuartTwistCount.vals
#print axioms QuartTwistCount.quart_twist_count
#print axioms QuartTwistCount.norm_mul4
#print axioms QuartTwistCount.unit_norm
#print axioms QuartTwistCount.quart_twist_hasse
#print axioms QuartTwistCount.J2_eq'
#print axioms QuartTwistCount.quart_twist_weil
#print axioms QuartTwistCount.fermat4_twist_sum
