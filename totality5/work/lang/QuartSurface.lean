/-
  lang/QuartSurface — T43, cycles 249–250: the diagonal quartic (K3) surface x⁴ + y⁴ + z⁴ = 1 over 𝔽_p, p ≡ 1 (mod 4).

  #{x⁴ + y⁴ + z⁴ = 1} = Σ_a N(a) T(1 − a), T(c) = #{y⁴ + z⁴ = c} (QuartTwistCount for c ≠ 0; T(0) = 4p − 3 or 1 as χ(−1) = ±1).
      quart_surface_odd    p ≡ 1 (mod 8):  #{x⁴ + y⁴ + z⁴ = 1} = p² + 17p + 4a² − 6a
      quart_surface_even   p ≡ 5 (mod 8):  #{x⁴ + y⁴ + z⁴ = 1} = p² − 3p − 4a² − 6a          (J = a + bi)
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.QuartTwistCount
import lang.QuartTwo

namespace QuartSurface

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius QuartChar QuartJacobi QuartPrimary QuartDup FermatQuartic QuartTwist QuartTwistCount
open LibRing (castZ castN)

variable (n : Nat)

def N4 : Int × Int := sumK (Cyclo4.cyc4 LibInt.intR) (fun x => sumK (Cyclo4.cyc4 LibInt.intR) (fun y => sumK (Cyclo4.cyc4 LibInt.intR) (fun z => delta (Cyclo4.cyc4 LibInt.intR) ((ring (4 * n + 3 + 1)).add ((ring (4 * n + 3 + 1)).add (q4 n x) (q4 n y)) (q4 n z)) (ring (4 * n + 3 + 1)).one) (LL n)) (LL n)) (LL n)

def T (ι c : Zp (4 * n + 3 + 1)) : Int × Int := sumK (Cyclo4.cyc4 LibInt.intR) (fun b => (Cyclo4.cyc4 LibInt.intR).mul (g4 n ι b) (g4 n ι ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg b)))) (LL n)

theorem T_eq (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (c : Zp (4 * n + 3 + 1)) :
    T n ι c = Fqc n c := by
  unfold Fqc T
  rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun x => step1c n hpr ι hi c x), FermatQuartic.step2 n hpr ι hi (fun a => g4 n ι ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg a)))]

theorem g4_sum (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) : sumK (Cyclo4.cyc4 LibInt.intR) (g4 n ι) (LL n) = (Int.ofNat (4 * n + 3 + 1 + 1), 0) := by
  unfold g4
  have T1 : sumK (Cyclo4.cyc4 LibInt.intR) (fun _ : Zp (4 * n + 3 + 1) => (Cyclo4.cyc4 LibInt.intR).one) (LL n) = (Int.ofNat (4 * n + 3 + 1 + 1), 0) := sum_oneq n _
  rw [sumK_add, sumK_add, sumK_add, T1, show sumK (Cyclo4.cyc4 LibInt.intR) (chi4 n ι) (LL n) = (Cyclo4.cyc4 LibInt.intR).zero from chi4_sum n hpr ι hi,
    show sumK (Cyclo4.cyc4 LibInt.intR) (rho n ι) (LL n) = (Cyclo4.cyc4 LibInt.intR).zero from rho_sum n hpr ι hi, show sumK (Cyclo4.cyc4 LibInt.intR) (chib n ι) (LL n) = (Cyclo4.cyc4 LibInt.intR).zero from chib_sum n hpr ι hi]
  apply Prod.ext
  · show Int.ofNat (4 * n + 3 + 1 + 1) + 0 + 0 + 0 = Int.ofNat (4 * n + 3 + 1 + 1); lib_int
  · show (0 : Int) + 0 + 0 + 0 = 0; rfl

/-- g4(b)g4(−b) by the sign of χ(−1). -/
theorem gg_odd (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (hs : chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) = (1, 0)) (b : Zp (4 * n + 3 + 1)) :
    (Cyclo4.cyc4 LibInt.intR).mul (g4 n ι b) (g4 n ι ((ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).zero ((ring (4 * n + 3 + 1)).neg b))) = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (4, 0) (g4 n ι b)) ((Cyclo4.cyc4 LibInt.intR).neg ((Cyclo4.cyc4 LibInt.intR).mul (3, 0) (delta (Cyclo4.cyc4 LibInt.intR) b (ring (4 * n + 3 + 1)).zero))) := by
  rw [show (ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).zero ((ring (4 * n + 3 + 1)).neg b) = (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) b by lib_ring]
  unfold g4
  rw [chi4_mul n hpr ι hi, rho_mul n hpr ι hi, chib_mul n hpr ι hi, rho_neg1 n hpr ι hi, chib_eq n hpr ι hi ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one), hs]
  unfold rho; rw [chib_eq n hpr ι hi]
  by_cases hb : b = (ring (4 * n + 3 + 1)).zero
  · rw [hb, chi4_zero]; unfold delta; rw [ite_pos' _ _ rfl]; rfl
  · unfold delta; rw [ite_neg' _ _ hb]
    rcases ResidueCriterion.chi4_cases n ι b with e | e | e | e | e
    · exact absurd e (chi4_ne n hpr ι hi b hb)
    all_goals (rw [e]; rfl)

theorem gg_even (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (hs : chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) = (-1, 0)) (b : Zp (4 * n + 3 + 1)) :
    (Cyclo4.cyc4 LibInt.intR).mul (g4 n ι b) (g4 n ι ((ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).zero ((ring (4 * n + 3 + 1)).neg b))) = delta (Cyclo4.cyc4 LibInt.intR) b (ring (4 * n + 3 + 1)).zero := by
  rw [show (ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).zero ((ring (4 * n + 3 + 1)).neg b) = (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) b by lib_ring]
  unfold g4
  rw [chi4_mul n hpr ι hi, rho_mul n hpr ι hi, chib_mul n hpr ι hi, rho_neg1 n hpr ι hi, chib_eq n hpr ι hi ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one), hs]
  unfold rho; rw [chib_eq n hpr ι hi]
  by_cases hb : b = (ring (4 * n + 3 + 1)).zero
  · rw [hb, chi4_zero]; unfold delta; rw [ite_pos' _ _ rfl]; rfl
  · unfold delta; rw [ite_neg' _ _ hb]
    rcases ResidueCriterion.chi4_cases n ι b with e | e | e | e | e
    · exact absurd e (chi4_ne n hpr ι hi b hb)
    all_goals (rw [e]; rfl)

theorem T_zero_odd (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (hs : chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) = (1, 0)) :
    T n ι (ring (4 * n + 3 + 1)).zero = (4 * Int.ofNat (4 * n + 3 + 1 + 1) + -3, 0) := by
  unfold T
  rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (gg_odd n hpr ι hi hs), sumK_add, ← mul_sumK, QuartCyclo.sC_neg, ← mul_sumK, g4_sum n hpr ι hi,
    show sumK (Cyclo4.cyc4 LibInt.intR) (fun b => delta (Cyclo4.cyc4 LibInt.intR) b (ring (4 * n + 3 + 1)).zero) (LL n) = (Cyclo4.cyc4 LibInt.intR).one from CMInert.complete_allZ (4 * n + 3 + 1) (Cyclo4.cyc4 LibInt.intR) (ring (4 * n + 3 + 1)).zero]
  apply Prod.ext
  · show 4 * Int.ofNat (4 * n + 3 + 1 + 1) + -(0 * 0) + -(3 * 1 + -(0 * 0)) = 4 * Int.ofNat (4 * n + 3 + 1 + 1) + -3; lib_int
  · show 4 * 0 + 0 * Int.ofNat (4 * n + 3 + 1 + 1) + -(3 * 0 + 0 * 1) = 0; lib_int

theorem T_zero_even (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (hs : chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) = (-1, 0)) :
    T n ι (ring (4 * n + 3 + 1)).zero = (Cyclo4.cyc4 LibInt.intR).one := by
  unfold T
  rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (gg_even n hpr ι hi hs)]
  exact CMInert.complete_allZ (4 * n + 3 + 1) (Cyclo4.cyc4 LibInt.intR) (ring (4 * n + 3 + 1)).zero

theorem stepz (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (X : Zp (4 * n + 3 + 1)) :
    sumK (Cyclo4.cyc4 LibInt.intR) (fun z => delta (Cyclo4.cyc4 LibInt.intR) ((ring (4 * n + 3 + 1)).add X (q4 n z)) (ring (4 * n + 3 + 1)).one) (LL n) = g4 n ι ((ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one ((ring (4 * n + 3 + 1)).neg X)) := by
  rw [← q4_count n hpr ι hi]
  exact sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun z => by
    unfold delta
    by_cases h : (ring (4 * n + 3 + 1)).add X (q4 n z) = (ring (4 * n + 3 + 1)).one
    · rw [ite_pos' _ _ h, ite_pos' _ _ (by rw [← h]; lib_ring)]
    · rw [ite_neg' _ _ h, ite_neg' _ _ (fun e => h (by rw [e]; lib_ring))]) _

theorem N4_sum (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) :
    N4 n = sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (g4 n ι a) (T n ι (om n a))) (LL n) := by
  unfold N4
  rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ (fun x => sumK (Cyclo4.cyc4 LibInt.intR) (fun y => g4 n ι ((ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one ((ring (4 * n + 3 + 1)).neg ((ring (4 * n + 3 + 1)).add (q4 n x) (q4 n y))))) (LL n))
    (fun x => sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun y => stepz n hpr ι hi _) _)]
  rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ (fun x => T n ι (om n (q4 n x))) (fun x => by
    rw [FermatQuartic.step2 n hpr ι hi (fun b => g4 n ι ((ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one ((ring (4 * n + 3 + 1)).neg ((ring (4 * n + 3 + 1)).add (q4 n x) b))))]
    unfold T
    exact sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun b => by rw [show (ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one ((ring (4 * n + 3 + 1)).neg ((ring (4 * n + 3 + 1)).add (q4 n x) b)) = (ring (4 * n + 3 + 1)).add (om n (q4 n x)) ((ring (4 * n + 3 + 1)).neg b) by unfold om; lib_ring]) _)]
  exact FermatQuartic.step2 n hpr ι hi (fun a => T n ι (om n a))

/-- the twist count as a function of a, with c = 1 − a. -/
def F4 (ι a : Zp (4 * n + 3 + 1)) : Int × Int :=
  (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (Int.ofNat (4 * n + 3 + 1 + 1), 0) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one))
      ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι (om n a)) ((Cyclo4.cyc4 LibInt.intR).add (Jq n (chi4 n ι)) (gconj (Jq n (chi4 n ι))))))
      ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one))))
      ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι (om n a)) (J2 n ι)) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι (om n a)) (J2 n ι))) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι (om n a)) (gconj (J2 n ι))) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι (om n a)) (gconj (J2 n ι)))))

def A0 (ι : Zp (4 * n + 3 + 1)) : Int × Int :=
  (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (Int.ofNat (4 * n + 3 + 1 + 1), 0) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)))

theorem T_split (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (a : Zp (4 * n + 3 + 1)) :
    T n ι (om n a) = (Cyclo4.cyc4 LibInt.intR).add (F4 n ι a) ((Cyclo4.cyc4 LibInt.intR).mul (delta (Cyclo4.cyc4 LibInt.intR) a (ring (4 * n + 3 + 1)).one) ((Cyclo4.cyc4 LibInt.intR).add (T n ι (ring (4 * n + 3 + 1)).zero) ((Cyclo4.cyc4 LibInt.intR).neg (A0 n ι)))) := by
  by_cases ha : a = (ring (4 * n + 3 + 1)).one
  · rw [ha, show om n (ring (4 * n + 3 + 1)).one = (ring (4 * n + 3 + 1)).zero by unfold om; lib_ring]
    have c0 : chi4 n ι (ring (4 * n + 3 + 1)).zero = (Cyclo4.cyc4 LibInt.intR).zero := chi4_zero n ι
    unfold F4 A0 delta; rw [ite_pos' _ _ rfl, show om n (ring (4 * n + 3 + 1)).one = (ring (4 * n + 3 + 1)).zero by unfold om; lib_ring, rho_zero, chib_zero, c0]
    show _ = (Cyclo4.cyc4 LibInt.intR).add _ ((Cyclo4.cyc4 LibInt.intR).mul (Cyclo4.cyc4 LibInt.intR).one _); lib_ring
  · have h1 : om n a ≠ (ring (4 * n + 3 + 1)).zero := fun e => ha (by calc a = (ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one ((ring (4 * n + 3 + 1)).neg (om n a)) := by unfold om; lib_ring
                                                        _ = (ring (4 * n + 3 + 1)).one := by rw [e]; lib_ring)
    rw [T_eq n hpr ι hi, quart_twist_count n hpr ι hi _ h1]
    unfold F4 delta; rw [ite_neg' _ _ ha]; lib_ring

theorem N4_formula (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) :
    N4 n = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (Int.ofNat (4 * n + 3 + 1 + 1), 0) (A0 n ι))
      ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).add (Jq n (chi4 n ι)) (gconj (Jq n (chi4 n ι)))) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (J2 n ι) (gconj (J2 n ι))) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one))))
      ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).add (J2 n ι) (J2 n ι)) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) (gconj (J2 n ι))) (gconj (Jq n (chi4 n ι))))))
      ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).add (gconj (J2 n ι)) (gconj (J2 n ι))) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (Jq n (chi4 n ι)) (J2 n ι)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)))))
      ((Cyclo4.cyc4 LibInt.intR).mul (4, 0) ((Cyclo4.cyc4 LibInt.intR).add (T n ι (ring (4 * n + 3 + 1)).zero) ((Cyclo4.cyc4 LibInt.intR).neg (A0 n ι)))) := by
  rw [N4_sum n hpr ι hi, sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun a => by rw [T_split n hpr ι hi a])]
  have hexp : ∀ a, (Cyclo4.cyc4 LibInt.intR).mul (g4 n ι a) ((Cyclo4.cyc4 LibInt.intR).add (F4 n ι a) ((Cyclo4.cyc4 LibInt.intR).mul (delta (Cyclo4.cyc4 LibInt.intR) a (ring (4 * n + 3 + 1)).one) ((Cyclo4.cyc4 LibInt.intR).add (T n ι (ring (4 * n + 3 + 1)).zero) ((Cyclo4.cyc4 LibInt.intR).neg (A0 n ι)))))
      = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (g4 n ι a) (A0 n ι))
        ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).add (Jq n (chi4 n ι)) (gconj (Jq n (chi4 n ι)))) ((Cyclo4.cyc4 LibInt.intR).mul (g4 n ι a) (rho n ι (om n a)))))
        ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).add (J2 n ι) (J2 n ι)) ((Cyclo4.cyc4 LibInt.intR).mul (g4 n ι a) (chib n ι (om n a)))))
        ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).add (gconj (J2 n ι)) (gconj (J2 n ι))) ((Cyclo4.cyc4 LibInt.intR).mul (g4 n ι a) (chi4 n ι (om n a)))))
        ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (delta (Cyclo4.cyc4 LibInt.intR) a (ring (4 * n + 3 + 1)).one) (g4 n ι a)) ((Cyclo4.cyc4 LibInt.intR).add (T n ι (ring (4 * n + 3 + 1)).zero) ((Cyclo4.cyc4 LibInt.intR).neg (A0 n ι)))) := fun a => by unfold F4 A0; lib_ring
  rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ hexp, sumK_add, sumK_add, sumK_add, sumK_add]
  have hp : ∀ (k : Int × Int) (f : Zp (4 * n + 3 + 1) → Int × Int), sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul k (f a)) (LL n) = (Cyclo4.cyc4 LibInt.intR).mul k (sumK (Cyclo4.cyc4 LibInt.intR) f (LL n)) := fun k f => (mul_sumK (Cyclo4.cyc4 LibInt.intR) k f (LL n)).symm
  have hq : ∀ (k : Int × Int) (f : Zp (4 * n + 3 + 1) → Int × Int), sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (f a) k) (LL n) = (Cyclo4.cyc4 LibInt.intR).mul (sumK (Cyclo4.cyc4 LibInt.intR) f (LL n)) k := fun k f => (sumK_mul (Cyclo4.cyc4 LibInt.intR) k f (LL n)).symm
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
  have SBB : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) (chib n ι (om n a))) (LL n) = gconj (Jq n (chi4 n ι)) := by rw [← Jb_conj n hpr ι hi]; rfl
  have R1 : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (g4 n ι a) (rho n ι (om n a))) (LL n) = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (J2 n ι) (gconj (J2 n ι))) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one) := by
    unfold g4
    rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ (fun a => (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (rho n ι (om n a)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι a) (rho n ι (om n a)))) ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι a) (rho n ι (om n a)))) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) (rho n ι (om n a)))) (fun a => by lib_ring),
      sumK_add, sumK_add, sumK_add, refl_om n (rho n ι), SR, SAR, J_rho n hpr ι hi, SBR]; lib_ring
  have R2 : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (g4 n ι a) (chib n ι (om n a))) (LL n) = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) (gconj (J2 n ι))) (gconj (Jq n (chi4 n ι))) := by
    unfold g4
    rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ (fun a => (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (chib n ι (om n a)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι a) (chib n ι (om n a)))) ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι a) (chib n ι (om n a)))) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) (chib n ι (om n a)))) (fun a => by lib_ring),
      sumK_add, sumK_add, sumK_add, refl_om n (chib n ι), SB, SAB, SRB, SBB]; lib_ring
  have R3 : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (g4 n ι a) (chi4 n ι (om n a))) (LL n) = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (Jq n (chi4 n ι)) (J2 n ι)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) := by
    unfold g4
    rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ (fun a => (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (chi4 n ι (om n a)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι a) (chi4 n ι (om n a)))) ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι a) (chi4 n ι (om n a)))) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) (chi4 n ι (om n a)))) (fun a => by lib_ring),
      sumK_add, sumK_add, sumK_add, refl_om n (chi4 n ι), SA, show sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι a) (chi4 n ι (om n a))) (LL n) = Jq n (chi4 n ι) from rfl,
      show sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (rho n ι a) (chi4 n ι (om n a))) (LL n) = J2 n ι from rfl, SBA]; lib_ring
  have g1 : g4 n ι (ring (4 * n + 3 + 1)).one = (4, 0) := by unfold g4; rw [chi_one n hpr ι hi, rho_one n hpr ι hi, chib_one n hpr ι hi]; rfl
  rw [hq, g4_sum n hpr ι hi, hp, R1, hp, R2, hp, R3, hq, FiniteRecChain.pick (Cyclo4.cyc4 LibInt.intR) (LL n) (CMInert.complete_allZ (4 * n + 3 + 1) (Cyclo4.cyc4 LibInt.intR)) (g4 n ι) (ring (4 * n + 3 + 1)).one, g1]

theorem J2_eq (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) : J2 n ι = (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) (Jq n (chi4 n ι)) := by
  have hs : (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) = (Cyclo4.cyc4 LibInt.intR).one := by
    rw [← chi4_mul n hpr ι hi, show (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) = (ring (4 * n + 3 + 1)).one by lib_ring]; exact chi_one n hpr ι hi
  rw [QuartDup.quart_dup n hpr ι hi]
  calc J2 n ι = (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one))) (J2 n ι) := by rw [hs]; lib_ring
    _ = _ := by lib_ring

theorem proj (u v : Int × Int) : ((Cyclo4.cyc4 LibInt.intR).add u v).1 = u.1 + v.1 ∧ ((Cyclo4.cyc4 LibInt.intR).add u v).2 = u.2 + v.2 ∧ ((Cyclo4.cyc4 LibInt.intR).mul u v).1 = u.1 * v.1 + -(u.2 * v.2) ∧
    ((Cyclo4.cyc4 LibInt.intR).mul u v).2 = u.1 * v.2 + u.2 * v.1 ∧ ((Cyclo4.cyc4 LibInt.intR).neg u).1 = -u.1 ∧ ((Cyclo4.cyc4 LibInt.intR).neg u).2 = -u.2 ∧ (gconj u).1 = u.1 ∧ (gconj u).2 = -u.2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **p ≡ 1 (mod 8)**: #{x⁴ + y⁴ + z⁴ = 1} = p² + 17p + 4a² − 6a. -/
theorem quart_surface_odd (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (m : Nat) (hm : n = 2 * m + 1) :
    (N4 n).1 = Int.ofNat (4 * n + 3 + 1 + 1) * Int.ofNat (4 * n + 3 + 1 + 1) + 17 * Int.ofNat (4 * n + 3 + 1 + 1)
      + 4 * ((Jq n (chi4 n ι)).1 * (Jq n (chi4 n ι)).1) + -(6 * (Jq n (chi4 n ι)).1) := by
  have hs := QuartTwo.chi_m1_odd n hpr ι hi m hm
  have hN := quart_norm n hpr ι hi
  rw [N4_formula n hpr ι hi, T_zero_odd n hpr ι hi hs, J2_eq n hpr ι hi]
  unfold A0
  rw [hs]
  generalize Jq n (chi4 n ι) = Jv at hN ⊢
  generalize Int.ofNat (4 * n + 3 + 1 + 1) = P at hN ⊢
  match Jv, hN with
  | (a, b), hN =>
  subst hN
  have pa : ∀ u v : Int × Int, ((Cyclo4.cyc4 LibInt.intR).add u v).1 = u.1 + v.1 := fun u v => (proj u v).1
  have pa2 : ∀ u v : Int × Int, ((Cyclo4.cyc4 LibInt.intR).add u v).2 = u.2 + v.2 := fun u v => (proj u v).2.1
  have pm : ∀ u v : Int × Int, ((Cyclo4.cyc4 LibInt.intR).mul u v).1 = u.1 * v.1 + -(u.2 * v.2) := fun u v => (proj u v).2.2.1
  have pm2 : ∀ u v : Int × Int, ((Cyclo4.cyc4 LibInt.intR).mul u v).2 = u.1 * v.2 + u.2 * v.1 := fun u v => (proj u v).2.2.2.1
  have pn : ∀ u : Int × Int, ((Cyclo4.cyc4 LibInt.intR).neg u).1 = -u.1 := fun u => (proj u u).2.2.2.2.1
  have pn2 : ∀ u : Int × Int, ((Cyclo4.cyc4 LibInt.intR).neg u).2 = -u.2 := fun u => (proj u u).2.2.2.2.2.1
  have pg : ∀ u : Int × Int, (gconj u).1 = u.1 := fun u => (proj u u).2.2.2.2.2.2.1
  have pg2 : ∀ u : Int × Int, (gconj u).2 = -u.2 := fun u => (proj u u).2.2.2.2.2.2.2
  repeat (first | rw [pa] | rw [pa2] | rw [pm] | rw [pm2] | rw [pn] | rw [pn2] | rw [pg] | rw [pg2])
  have pf : ∀ x y : Int, (x, y).1 = x := fun _ _ => rfl
  have ps : ∀ x y : Int, (x, y).2 = y := fun _ _ => rfl
  have o1 : ((Cyclo4.cyc4 LibInt.intR).one).1 = 1 := rfl
  have o2 : ((Cyclo4.cyc4 LibInt.intR).one).2 = 0 := rfl
  repeat rw [o1]
  repeat rw [o2]
  repeat rw [pf]
  repeat rw [ps]
  lib_int


/-- **p ≡ 5 (mod 8)**: #{x⁴ + y⁴ + z⁴ = 1} = p² − 3p − 4a² − 6a. -/
theorem quart_surface_even (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (m : Nat) (hm : n = 2 * m) :
    (N4 n).1 = Int.ofNat (4 * n + 3 + 1 + 1) * Int.ofNat (4 * n + 3 + 1 + 1) + -(3 * Int.ofNat (4 * n + 3 + 1 + 1))
      + -(4 * ((Jq n (chi4 n ι)).1 * (Jq n (chi4 n ι)).1)) + -(6 * (Jq n (chi4 n ι)).1) := by
  have hs := QuartTwo.chi_m1_even n hpr ι hi m hm
  have hN := quart_norm n hpr ι hi
  rw [N4_formula n hpr ι hi, T_zero_even n hpr ι hi hs, J2_eq n hpr ι hi]
  unfold A0
  rw [hs]
  generalize Jq n (chi4 n ι) = Jv at hN ⊢
  generalize Int.ofNat (4 * n + 3 + 1 + 1) = P at hN ⊢
  match Jv, hN with
  | (a, b), hN =>
  subst hN
  have pa : ∀ u v : Int × Int, ((Cyclo4.cyc4 LibInt.intR).add u v).1 = u.1 + v.1 := fun u v => (proj u v).1
  have pa2 : ∀ u v : Int × Int, ((Cyclo4.cyc4 LibInt.intR).add u v).2 = u.2 + v.2 := fun u v => (proj u v).2.1
  have pm : ∀ u v : Int × Int, ((Cyclo4.cyc4 LibInt.intR).mul u v).1 = u.1 * v.1 + -(u.2 * v.2) := fun u v => (proj u v).2.2.1
  have pm2 : ∀ u v : Int × Int, ((Cyclo4.cyc4 LibInt.intR).mul u v).2 = u.1 * v.2 + u.2 * v.1 := fun u v => (proj u v).2.2.2.1
  have pn : ∀ u : Int × Int, ((Cyclo4.cyc4 LibInt.intR).neg u).1 = -u.1 := fun u => (proj u u).2.2.2.2.1
  have pn2 : ∀ u : Int × Int, ((Cyclo4.cyc4 LibInt.intR).neg u).2 = -u.2 := fun u => (proj u u).2.2.2.2.2.1
  have pg : ∀ u : Int × Int, (gconj u).1 = u.1 := fun u => (proj u u).2.2.2.2.2.2.1
  have pg2 : ∀ u : Int × Int, (gconj u).2 = -u.2 := fun u => (proj u u).2.2.2.2.2.2.2
  repeat (first | rw [pa] | rw [pa2] | rw [pm] | rw [pm2] | rw [pn] | rw [pn2] | rw [pg] | rw [pg2])
  have pf : ∀ x y : Int, (x, y).1 = x := fun _ _ => rfl
  have ps : ∀ x y : Int, (x, y).2 = y := fun _ _ => rfl
  have o1 : ((Cyclo4.cyc4 LibInt.intR).one).1 = 1 := rfl
  have o2 : ((Cyclo4.cyc4 LibInt.intR).one).2 = 0 := rfl
  repeat rw [o1]
  repeat rw [o2]
  repeat rw [pf]
  repeat rw [ps]
  lib_int

end QuartSurface
#print axioms QuartSurface.T_eq
#print axioms QuartSurface.g4_sum
#print axioms QuartSurface.gg_odd
#print axioms QuartSurface.gg_even
#print axioms QuartSurface.T_zero_odd
#print axioms QuartSurface.T_zero_even
#print axioms QuartSurface.stepz
#print axioms QuartSurface.N4_sum
#print axioms QuartSurface.T_split
#print axioms QuartSurface.N4_formula
#print axioms QuartSurface.J2_eq
#print axioms QuartSurface.proj
#print axioms QuartSurface.quart_surface_odd
#print axioms QuartSurface.quart_surface_even
