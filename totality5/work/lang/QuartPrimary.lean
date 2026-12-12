/-
  lang/QuartPrimary — T43, cycle 230: the quartic Jacobi sum mod 4 (primary normalisation).

  p = 4n + 5, χ quartic, J = J(χ, χ) = Σ_t f(t), f(t) = χ(t)χ(1 − t) = χ(t(1 − t)), J = a + bi. The involution t ↦ 1 − t fixes
  only h = 1/2 (Pairing), f(h) = χ(1/4) = ρ(h) is real, and Re f ≡ [f real], Im f ≡ [f imaginary] (mod 2). With
  Σ_t [f real] − [f imaginary] = Σ_t ρ(t(1 − t)) = −1 and Σ_t [f ≠ 0] = p − 2:
      quart_primary   a = Re ρ(h) + 2n + 4K,  b = 2n + 2 + 4K'      (so a ≡ −1, b ≡ (p − 1)/2 mod 4 once ρ(h) = χ(−1))
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.ResidueCriterion

namespace QuartPrimary

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius QuartChar QuartJacobi Pairing
open LibRing (castZ castN)

variable (n : Nat)

def om (t : Zp (4 * n + 3 + 1)) : Zp (4 * n + 3 + 1) := (ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one ((ring (4 * n + 3 + 1)).neg t)
def f (ι t : Zp (4 * n + 3 + 1)) : Int × Int := (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι t) (chi4 n ι (om n t))
def h : Zp (4 * n + 3 + 1) := mk (4 * n + 3 + 1) (2 * n + 3)

theorem om_om (t : Zp (4 * n + 3 + 1)) : om n (om n t) = t := by unfold om; lib_ring

theorem f_om (ι t : Zp (4 * n + 3 + 1)) : f n ι (om n t) = f n ι t := by
  unfold f; rw [om_om]; exact (Cyclo4.cyc4 LibInt.intR).mul_comm _ _

theorem hh : (ring (4 * n + 3 + 1)).add (h n) (h n) = (ring (4 * n + 3 + 1)).one := Subtype.ext (by
  show md (4 * n + 3 + 1) (md (4 * n + 3 + 1) (2 * n + 3) + md (4 * n + 3 + 1) (2 * n + 3)) = md (4 * n + 3 + 1) 1
  rw [← md_add2, show 2 * n + 3 + (2 * n + 3) = 1 + (4 * n + 3 + 1 + 1) by lib_nat, md_add_p])

theorem om_h : om n (h n) = h n := by
  unfold om; rw [← hh n]; lib_ring

theorem fix_h (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (t : Zp (4 * n + 3 + 1)) (e : om n t = t) : t = h n := by
  have e2 : (ring (4 * n + 3 + 1)).add t t = (ring (4 * n + 3 + 1)).add (h n) (h n) := by
    rw [hh]; calc (ring (4 * n + 3 + 1)).add t t = (ring (4 * n + 3 + 1)).add t (om n t) := by rw [e]
      _ = (ring (4 * n + 3 + 1)).one := by unfold om; lib_ring
  have e3 : (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one (ring (4 * n + 3 + 1)).one) ((ring (4 * n + 3 + 1)).add t ((ring (4 * n + 3 + 1)).neg (h n))) = (ring (4 * n + 3 + 1)).zero := by
    calc _ = (ring (4 * n + 3 + 1)).add ((ring (4 * n + 3 + 1)).add t t) ((ring (4 * n + 3 + 1)).neg ((ring (4 * n + 3 + 1)).add (h n) (h n))) := by lib_ring
      _ = (ring (4 * n + 3 + 1)).zero := by rw [e2]; lib_ring
  cases nozd (4 * n + 3) hpr _ _ e3 with
  | inl e4 => exact absurd e4 (Eisen.two_ne_zero' (4 * n + 3) (by rw [show 4 * n + 3 = (4 * n + 1) + 2 by lib_nat]; exact Nat.le_add_left 2 _))
  | inr e4 => calc t = (ring (4 * n + 3 + 1)).add ((ring (4 * n + 3 + 1)).add t ((ring (4 * n + 3 + 1)).neg (h n))) (h n) := by lib_ring
      _ = h n := by rw [e4]; lib_ring

theorem sum_fst {A : Type} (g : A → Int × Int) : ∀ l : List A, (sumK (Cyclo4.cyc4 LibInt.intR) g l).1 = sumK LibInt.intR (fun x => (g x).1) l
  | [] => rfl
  | a :: as => by show (g a).1 + (sumK (Cyclo4.cyc4 LibInt.intR) g as).1 = _; rw [sum_fst g as]; rfl

theorem sum_snd {A : Type} (g : A → Int × Int) : ∀ l : List A, (sumK (Cyclo4.cyc4 LibInt.intR) g l).2 = sumK LibInt.intR (fun x => (g x).2) l
  | [] => rfl
  | a :: as => by show (g a).2 + (sumK (Cyclo4.cyc4 LibInt.intR) g as).2 = _; rw [sum_snd g as]; rfl

/-- the fixed-point part of the pairing. -/
theorem fixed_sum (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (F : Zp (4 * n + 3 + 1) → Int) :
    sumK LibInt.intR (fun x => eqI (4 * n + 3) (om n x) x * F x) (LL n) = F (h n) := by
  rw [← FiniteRecChain.pick LibInt.intR (LL n) (CMInert.complete_allZ (4 * n + 3 + 1) LibInt.intR) F (h n)]
  exact sumK_ext LibInt.intR _ _ (fun x => by
    unfold eqI delta
    by_cases hx : x = h n
    · rw [ite_pos' _ _ (show om n x = x by rw [hx]; exact om_h n), ite_pos' _ _ hx]; rfl
    · rw [ite_neg' _ _ (fun e => hx (fix_h n hpr x e)), ite_neg' _ _ hx]; rfl) _

theorem pair (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (F : Zp (4 * n + 3 + 1) → Int) (hF : ∀ x, F (om n x) = F x) :
    sumK LibInt.intR F (LL n) = F (h n) + 2 * sumK LibInt.intR (fun x => ltI (4 * n + 3) x (om n x) * F x) (LL n) := by
  rw [Pairing.pairing (4 * n + 3) (om n) (om_om n) F hF (LL n) (CMInert.complete_allZ (4 * n + 3 + 1) LibInt.intR), fixed_sum n hpr]

/-! ## sums of integers -/

theorem sI_add {A : Type} (F G : A → Int) (l : List A) : sumK LibInt.intR (fun x => F x + G x) l = sumK LibInt.intR F l + sumK LibInt.intR G l :=
  sumK_add LibInt.intR F G l
theorem sI_mul {A : Type} (c : Int) (F : A → Int) (l : List A) : sumK LibInt.intR (fun x => c * F x) l = c * sumK LibInt.intR F l :=
  (mul_sumK LibInt.intR c F l).symm
theorem sI_neg {A : Type} (F : A → Int) : ∀ l : List A, sumK LibInt.intR (fun x => -F x) l = -sumK LibInt.intR F l
  | [] => rfl
  | a :: as => by show -F a + sumK LibInt.intR (fun x => -F x) as = -(F a + sumK LibInt.intR F as); rw [sI_neg F as]; lib_int

/-! ## the summand f(t) = χ(t(1 − t)) -/

theorem f_eq (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (t : Zp (4 * n + 3 + 1)) : f n ι t = chi4 n ι ((ring (4 * n + 3 + 1)).mul t (om n t)) :=
  (chi4_mul n hpr ι hi t (om n t)).symm

def Ri (ι t : Zp (4 * n + 3 + 1)) : Int := (f n ι t).1 * (f n ι t).1
def Ii (ι t : Zp (4 * n + 3 + 1)) : Int := (f n ι t).2 * (f n ι t).2
def c1 (ι t : Zp (4 * n + 3 + 1)) : Int := -(((f n ι t).1 * (f n ι t).1 - (f n ι t).1) / 2)
def c2 (ι t : Zp (4 * n + 3 + 1)) : Int := -(((f n ι t).2 * (f n ι t).2 - (f n ι t).2) / 2)

theorem dec1 (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (t : Zp (4 * n + 3 + 1)) : (f n ι t).1 = Ri n ι t + 2 * c1 n ι t := by
  unfold Ri c1; rw [f_eq n hpr ι hi]
  rcases ResidueCriterion.chi4_cases n ι ((ring (4 * n + 3 + 1)).mul t (om n t)) with e | e | e | e | e <;> rw [e] <;> rfl

theorem dec2 (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (t : Zp (4 * n + 3 + 1)) : (f n ι t).2 = Ii n ι t + 2 * c2 n ι t := by
  unfold Ii c2; rw [f_eq n hpr ι hi]
  rcases ResidueCriterion.chi4_cases n ι ((ring (4 * n + 3 + 1)).mul t (om n t)) with e | e | e | e | e <;> rw [e] <;> rfl

/-- Ri − Ii is the real part of f² = ρ(t)ρ(1 − t). -/
theorem RmI (ι t : Zp (4 * n + 3 + 1)) : Ri n ι t + -Ii n ι t = ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι t) (rho n ι (om n t))).1 := by
  have e : (Cyclo4.cyc4 LibInt.intR).mul (rho n ι t) (rho n ι (om n t)) = (Cyclo4.cyc4 LibInt.intR).mul (f n ι t) (f n ι t) := by unfold rho f; lib_ring
  rw [e]; rfl

/-- chi4 x ≠ 0 for x ≠ 0. -/
theorem chi4_ne (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (x : Zp (4 * n + 3 + 1)) (hx : x ≠ (ring (4 * n + 3 + 1)).zero) : chi4 n ι x ≠ (0, 0) := fun e => by
  have h1 : (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι x) (chi4 n ι (ivq n x)) = (Cyclo4.cyc4 LibInt.intR).one := by
    rw [← chi4_mul n hpr ι hi, (ring (4 * n + 3 + 1)).mul_comm, ivq_mul n hpr x hx]; exact chi_one n hpr ι hi
  rw [e] at h1
  have h2 : (Cyclo4.cyc4 LibInt.intR).zero = (Cyclo4.cyc4 LibInt.intR).one := (show (Cyclo4.cyc4 LibInt.intR).mul (Cyclo4.cyc4 LibInt.intR).zero (chi4 n ι (ivq n x)) = (Cyclo4.cyc4 LibInt.intR).zero by lib_ring).symm.trans h1
  exact absurd (congrArg Prod.fst h2) (fun e' => Nat.noConfusion (Int.ofNat.inj e'))

/-- Ri + Ii = [t ≠ 0][t ≠ 1]. -/
theorem RpI (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (t : Zp (4 * n + 3 + 1)) :
    Ri n ι t + Ii n ι t = 1 + -(delta LibInt.intR t (ring (4 * n + 3 + 1)).zero) + -(delta LibInt.intR t (ring (4 * n + 3 + 1)).one) := by
  unfold Ri Ii; rw [f_eq n hpr ι hi]
  by_cases h0 : t = (ring (4 * n + 3 + 1)).zero
  · rw [h0, show (ring (4 * n + 3 + 1)).mul (ring (4 * n + 3 + 1)).zero (om n (ring (4 * n + 3 + 1)).zero) = (ring (4 * n + 3 + 1)).zero by lib_ring, chi4_zero]
    unfold delta; rw [ite_pos' _ _ rfl, ite_neg' _ _ (fun e => PowerSum.one_ne_zero' (4 * n + 3) e.symm)]; rfl
  · by_cases h1 : t = (ring (4 * n + 3 + 1)).one
    · rw [h1, show (ring (4 * n + 3 + 1)).mul (ring (4 * n + 3 + 1)).one (om n (ring (4 * n + 3 + 1)).one) = (ring (4 * n + 3 + 1)).zero by unfold om; lib_ring, chi4_zero]
      unfold delta; rw [ite_neg' _ _ (fun e => PowerSum.one_ne_zero' (4 * n + 3) e), ite_pos' _ _ rfl]; rfl
    · have hx : (ring (4 * n + 3 + 1)).mul t (om n t) ≠ (ring (4 * n + 3 + 1)).zero := fun e => by
        cases nozd (4 * n + 3) hpr _ _ e with
        | inl e1 => exact h0 e1
        | inr e1 => exact h1 (by
            calc t = (ring (4 * n + 3 + 1)).add t (om n t) := by rw [e1]; lib_ring
              _ = (ring (4 * n + 3 + 1)).one := by unfold om; lib_ring)
      unfold delta; rw [ite_neg' _ _ h0, ite_neg' _ _ h1]
      rcases ResidueCriterion.chi4_cases n ι ((ring (4 * n + 3 + 1)).mul t (om n t)) with e | e | e | e | e
      · exact absurd e (chi4_ne n hpr ι hi _ hx)
      all_goals (rw [e]; rfl)

/-! ## the sums -/

theorem sum_one : sumK LibInt.intR (fun _ : Zp (4 * n + 3 + 1) => (1 : Int)) (LL n) = Int.ofNat (4 * n + 3 + 1 + 1) :=
  (sum_fst (fun _ : Zp (4 * n + 3 + 1) => (Cyclo4.cyc4 LibInt.intR).one) (LL n)).symm.trans (congrArg Prod.fst (sum_oneq n _))

theorem sum_delta (z : Zp (4 * n + 3 + 1)) : sumK LibInt.intR (fun t => delta LibInt.intR t z) (LL n) = 1 :=
  CMInert.complete_allZ (4 * n + 3 + 1) LibInt.intR z

theorem sum_RpI (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) :
    sumK LibInt.intR (Ri n ι) (LL n) + sumK LibInt.intR (Ii n ι) (LL n) = Int.ofNat (4 * n + 3 + 1 + 1) + -2 := by
  rw [← sI_add, sumK_ext LibInt.intR _ _ (RpI n hpr ι hi), sI_add, sI_add, sI_neg, sI_neg, sum_one, sum_delta, sum_delta]; lib_int

/-- J(ρ, ρ) = −1. -/
theorem J_rho (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) :
    sumK (Cyclo4.cyc4 LibInt.intR) (fun t => (Cyclo4.cyc4 LibInt.intR).mul (rho n ι t) (rho n ι (om n t))) (LL n) = (Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one := by
  rw [← FiniteRecChain.reindex (Cyclo4.cyc4 LibInt.intR) (LL n) (CMInert.complete_allZ (4 * n + 3 + 1) (Cyclo4.cyc4 LibInt.intR)) ((ring (4 * n + 3 + 1)).neg) ((ring (4 * n + 3 + 1)).neg) (fun x => by lib_ring) (fun x => by lib_ring)]
  rw [← D_ne' n hpr (rho n ι) (rho_mul n hpr ι hi) (rho_one n hpr ι hi) (rho_zero n ι) (rho_sum n hpr ι hi) (ring (4 * n + 3 + 1)).one (fun e => PowerSum.one_ne_zero' (4 * n + 3) e)]
  exact sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun b => by
    show (Cyclo4.cyc4 LibInt.intR).mul (rho n ι ((ring (4 * n + 3 + 1)).neg b)) (rho n ι (om n ((ring (4 * n + 3 + 1)).neg b))) = (Cyclo4.cyc4 LibInt.intR).mul (rho n ι ((ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one b)) (rho n ι (ivq n b))
    rw [rho_iv n hpr ι hi, show om n ((ring (4 * n + 3 + 1)).neg b) = (ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one b by unfold om; lib_ring,
      show (ring (4 * n + 3 + 1)).neg b = (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) b by lib_ring, rho_mul n hpr ι hi, rho_neg1 n hpr ι hi]
    lib_ring) _

theorem sum_RmI (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) :
    sumK LibInt.intR (Ri n ι) (LL n) + -sumK LibInt.intR (Ii n ι) (LL n) = -1 := by
  rw [← sI_neg, ← sI_add, sumK_ext LibInt.intR _ _ (RmI n ι), ← sum_fst, J_rho n hpr ι hi]; rfl

theorem two_cancel (x y : Int) (h : 2 * x = 2 * y) : x = y := by
  have h2 : 2 * (x + -y) = 0 := by
    calc 2 * (x + -y) = 2 * x + -(2 * y) := by lib_int
      _ = 2 * y + -(2 * y) := by rw [h]
      _ = 0 := by lib_int
  cases LibInt.int_noZD _ _ h2 with
  | inl e => exact absurd e (fun e' => Nat.noConfusion (Int.ofNat.inj e'))
  | inr e => calc x = (x + -y) + y := by lib_int
      _ = y := by rw [e]; exact LibInt.intR.zero_add y

theorem sum_Ri (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) : sumK LibInt.intR (Ri n ι) (LL n) = 2 * Int.ofNat n + 1 := by
  apply two_cancel
  have e1 := sum_RpI n hpr ι hi
  have e2 := sum_RmI n hpr ι hi
  rw [show Int.ofNat (4 * n + 3 + 1 + 1) = 4 * Int.ofNat n + 5 from rfl] at e1
  calc 2 * sumK LibInt.intR (Ri n ι) (LL n) = (sumK LibInt.intR (Ri n ι) (LL n) + sumK LibInt.intR (Ii n ι) (LL n)) + (sumK LibInt.intR (Ri n ι) (LL n) + -sumK LibInt.intR (Ii n ι) (LL n)) := by lib_int
    _ = 2 * (2 * Int.ofNat n + 1) := by rw [e1, e2]; lib_int

theorem sum_Ii (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) : sumK LibInt.intR (Ii n ι) (LL n) = 2 * Int.ofNat n + 2 := by
  apply two_cancel
  have e1 := sum_RpI n hpr ι hi
  have e2 := sum_RmI n hpr ι hi
  rw [show Int.ofNat (4 * n + 3 + 1 + 1) = 4 * Int.ofNat n + 5 from rfl] at e1
  calc 2 * sumK LibInt.intR (Ii n ι) (LL n) = (sumK LibInt.intR (Ri n ι) (LL n) + sumK LibInt.intR (Ii n ι) (LL n)) + -(sumK LibInt.intR (Ri n ι) (LL n) + -sumK LibInt.intR (Ii n ι) (LL n)) := by lib_int
    _ = 2 * (2 * Int.ofNat n + 2) := by rw [e1, e2]; lib_int

/-! ## the fixed point h = 1/2 -/

theorem h_ne (_hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) : h n ≠ (ring (4 * n + 3 + 1)).zero := fun e => PowerSum.one_ne_zero' (4 * n + 3) (by rw [← hh n, e]; lib_ring)

theorem f_h (ι : Zp (4 * n + 3 + 1)) : f n ι (h n) = rho n ι (h n) := by unfold f; rw [om_h]; rfl

theorem rho_real (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (x : Zp (4 * n + 3 + 1)) (hx : x ≠ (ring (4 * n + 3 + 1)).zero) :
    rho n ι x = (1, 0) ∨ rho n ι x = (-1, 0) := by
  unfold rho
  rcases ResidueCriterion.chi4_cases n ι x with e | e | e | e | e
  · exact absurd e (chi4_ne n hpr ι hi x hx)
  · rw [e]; exact Or.inl rfl
  · rw [e]; exact Or.inr rfl
  · rw [e]; exact Or.inl rfl
  · rw [e]; exact Or.inr rfl

/-- **The quartic Jacobi sum mod 4**: J = a + bi with a = Re ρ(1/2) + 2n + 4K and b = 2n + 2 + 4K' (p = 4n + 5). -/
theorem quart_mod4 (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) :
    ∃ K K' : Int, (Jq n (chi4 n ι)).1 = (rho n ι (h n)).1 + 2 * Int.ofNat n + 4 * K ∧ (Jq n (chi4 n ι)).2 = 2 * Int.ofNat n + 2 + 4 * K' := by
  have hJ : Jq n (chi4 n ι) = sumK (Cyclo4.cyc4 LibInt.intR) (f n ι) (LL n) := rfl
  have hRi : ∀ x, Ri n ι (om n x) = Ri n ι x := fun x => by unfold Ri; rw [f_om]
  have hIi : ∀ x, Ii n ι (om n x) = Ii n ι x := fun x => by unfold Ii; rw [f_om]
  have pa := pair n hpr (fun t => (f n ι t).1) (fun x => by show (f n ι (om n x)).1 = _; rw [f_om])
  have pb := pair n hpr (fun t => (f n ι t).2) (fun x => by show (f n ι (om n x)).2 = _; rw [f_om])
  have pR := pair n hpr (Ri n ι) hRi
  have pI := pair n hpr (Ii n ι) hIi
  have da : sumK LibInt.intR (fun x => ltI (4 * n + 3) x (om n x) * (f n ι x).1) (LL n) = sumK LibInt.intR (fun x => ltI (4 * n + 3) x (om n x) * Ri n ι x) (LL n) + 2 * sumK LibInt.intR (fun x => ltI (4 * n + 3) x (om n x) * c1 n ι x) (LL n) := by
    rw [← sI_mul, ← sI_add]; exact sumK_ext LibInt.intR _ _ (fun x => by show _ * (f n ι x).1 = _; rw [dec1 n hpr ι hi]; lib_int) _
  have db : sumK LibInt.intR (fun x => ltI (4 * n + 3) x (om n x) * (f n ι x).2) (LL n) = sumK LibInt.intR (fun x => ltI (4 * n + 3) x (om n x) * Ii n ι x) (LL n) + 2 * sumK LibInt.intR (fun x => ltI (4 * n + 3) x (om n x) * c2 n ι x) (LL n) := by
    rw [← sI_mul, ← sI_add]; exact sumK_ext LibInt.intR _ _ (fun x => by show _ * (f n ι x).2 = _; rw [dec2 n hpr ι hi]; lib_int) _
  have hfh : (f n ι (h n)).1 * (f n ι (h n)).1 = 1 ∧ (f n ι (h n)).2 = 0 := by
    rw [f_h]; rcases rho_real n hpr ι hi (h n) (h_ne n hpr) with e | e <;> rw [e] <;> exact ⟨rfl, rfl⟩
  refine ⟨sumK LibInt.intR (fun x => ltI (4 * n + 3) x (om n x) * c1 n ι x) (LL n), sumK LibInt.intR (fun x => ltI (4 * n + 3) x (om n x) * c2 n ι x) (LL n), ?_, ?_⟩
  · rw [hJ, sum_fst, pa, da, ← f_h]
    have e1 : 2 * sumK LibInt.intR (fun x => ltI (4 * n + 3) x (om n x) * Ri n ι x) (LL n) = 2 * Int.ofNat n := by
      have := pR; rw [sum_Ri n hpr ι hi] at this
      have hr : Ri n ι (h n) = 1 := hfh.1
      rw [hr] at this
      calc _ = (1 + 2 * sumK LibInt.intR (fun x => ltI (4 * n + 3) x (om n x) * Ri n ι x) (LL n)) + -1 := by lib_int
        _ = 2 * Int.ofNat n := by rw [← this]; lib_int
    show (f n ι (h n)).1 + 2 * (sumK LibInt.intR (fun x => ltI (4 * n + 3) x (om n x) * Ri n ι x) (LL n) + 2 * sumK LibInt.intR (fun x => ltI (4 * n + 3) x (om n x) * c1 n ι x) (LL n)) = _
    rw [show ∀ u v w : Int, u + 2 * (v + 2 * w) = u + 2 * v + 4 * w from fun u v w => by lib_int, e1]
  · rw [hJ, sum_snd, pb, db, hfh.2]
    have e1 : 2 * sumK LibInt.intR (fun x => ltI (4 * n + 3) x (om n x) * Ii n ι x) (LL n) = 2 * Int.ofNat n + 2 := by
      have := pI; rw [sum_Ii n hpr ι hi] at this
      have hr : Ii n ι (h n) = 0 := by unfold Ii; rw [hfh.2]; rfl
      rw [hr] at this
      calc _ = 0 + 2 * sumK LibInt.intR (fun x => ltI (4 * n + 3) x (om n x) * Ii n ι x) (LL n) := by lib_int
        _ = 2 * Int.ofNat n + 2 := by rw [← this]
    show 0 + 2 * (sumK LibInt.intR (fun x => ltI (4 * n + 3) x (om n x) * Ii n ι x) (LL n) + 2 * sumK LibInt.intR (fun x => ltI (4 * n + 3) x (om n x) * c2 n ι x) (LL n)) = _
    rw [show ∀ v w : Int, 0 + 2 * (v + 2 * w) = 2 * v + 4 * w from fun v w => by lib_int, e1]

/-! ## ρ(1/2) = χ(−1) -/

theorem rho_sq (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (y : Zp (4 * n + 3 + 1)) (hy : y ≠ (ring (4 * n + 3 + 1)).zero) : rho n ι ((ring (4 * n + 3 + 1)).mul y y) = (Cyclo4.cyc4 LibInt.intR).one := by
  rw [rho_mul n hpr ι hi]
  rcases rho_real n hpr ι hi y hy with e | e <;> rw [e] <;> rfl

theorem two_eq (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) :
    (ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one (ring (4 * n + 3 + 1)).one = (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).neg ι) ((ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one ι) ((ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one ι)) := by
  calc (ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one (ring (4 * n + 3 + 1)).one = (ring (4 * n + 3 + 1)).add ((ring (4 * n + 3 + 1)).neg ((ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) ((ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one (ring (4 * n + 3 + 1)).one))) ((ring (4 * n + 3 + 1)).neg ((ring (4 * n + 3 + 1)).add ι ((ring (4 * n + 3 + 1)).mul ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)))) := by lib_ring
    _ = (ring (4 * n + 3 + 1)).add ((ring (4 * n + 3 + 1)).neg ((ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).mul ι ι) ((ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one (ring (4 * n + 3 + 1)).one))) ((ring (4 * n + 3 + 1)).neg ((ring (4 * n + 3 + 1)).add ι ((ring (4 * n + 3 + 1)).mul ι ((ring (4 * n + 3 + 1)).mul ι ι)))) := by rw [hi]
    _ = _ := by lib_ring

theorem rho_two (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) : rho n ι ((ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one (ring (4 * n + 3 + 1)).one) = chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) := by
  have h1 : (ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one ι ≠ (ring (4 * n + 3 + 1)).zero := fun e => Eisen.two_ne_zero' (4 * n + 3) (by rw [show 4 * n + 3 = (4 * n + 1) + 2 by lib_nat]; exact Nat.le_add_left 2 _) (by
    have ei : ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one := by calc ι = (ring (4 * n + 3 + 1)).add ((ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one ι) ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) := by lib_ring
                                              _ = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one := by rw [e]; lib_ring
    have := hi; rw [ei] at this
    calc (ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one (ring (4 * n + 3 + 1)).one = (ring (4 * n + 3 + 1)).add ((ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) (ring (4 * n + 3 + 1)).one := by lib_ring
      _ = (ring (4 * n + 3 + 1)).zero := by rw [this]; lib_ring)
  rw [two_eq n ι hi, rho_mul n hpr ι hi, rho_sq n hpr ι hi _ h1, show (ring (4 * n + 3 + 1)).neg ι = (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) ι by lib_ring, rho_mul n hpr ι hi, rho_neg1 n hpr ι hi]
  show (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (Cyclo4.cyc4 LibInt.intR).one ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ι) (chi4 n ι ι))) (Cyclo4.cyc4 LibInt.intR).one = _
  rw [← chi4_mul n hpr ι hi, hi]; lib_ring

theorem rho_h (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) : rho n ι (h n) = chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) := by
  have h2 : (ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one (ring (4 * n + 3 + 1)).one ≠ (ring (4 * n + 3 + 1)).zero := Eisen.two_ne_zero' (4 * n + 3) (by rw [show 4 * n + 3 = (4 * n + 1) + 2 by lib_nat]; exact Nat.le_add_left 2 _)
  have e1 : (Cyclo4.cyc4 LibInt.intR).mul (rho n ι (h n)) (rho n ι ((ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one (ring (4 * n + 3 + 1)).one)) = (Cyclo4.cyc4 LibInt.intR).one := by
    rw [← rho_mul n hpr ι hi, show (ring (4 * n + 3 + 1)).mul (h n) ((ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one (ring (4 * n + 3 + 1)).one) = (ring (4 * n + 3 + 1)).add (h n) (h n) by lib_ring, hh, rho_one n hpr ι hi]
  have e2 : (Cyclo4.cyc4 LibInt.intR).mul (rho n ι ((ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one (ring (4 * n + 3 + 1)).one)) (rho n ι ((ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one (ring (4 * n + 3 + 1)).one)) = (Cyclo4.cyc4 LibInt.intR).one := by
    rw [← rho_mul n hpr ι hi]; exact rho_sq n hpr ι hi _ h2
  rw [← rho_two n hpr ι hi]
  calc rho n ι (h n) = (Cyclo4.cyc4 LibInt.intR).mul (rho n ι (h n)) ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι ((ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one (ring (4 * n + 3 + 1)).one)) (rho n ι ((ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one (ring (4 * n + 3 + 1)).one))) := by rw [e2]; lib_ring
    _ = (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι (h n)) (rho n ι ((ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one (ring (4 * n + 3 + 1)).one))) (rho n ι ((ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one (ring (4 * n + 3 + 1)).one)) := by lib_ring
    _ = _ := by rw [e1]; lib_ring

/-- **−χ(−1)J is primary**: J = a + bi with a = χ(−1) + 2n + 4K, b = 2n + 2 + 4K' (p = 4n + 5), i.e. a ≡ −1 and b ≡ (p − 1)/2 (mod 4). -/
theorem quart_primary (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) :
    ∃ K K' : Int, (Jq n (chi4 n ι)).1 = (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)).1 + 2 * Int.ofNat n + 4 * K ∧ (Jq n (chi4 n ι)).2 = 2 * Int.ofNat n + 2 + 4 * K' := by
  rw [← rho_h n hpr ι hi]; exact quart_mod4 n hpr ι hi

end QuartPrimary

#print axioms QuartPrimary.om_om
#print axioms QuartPrimary.f_om
#print axioms QuartPrimary.hh
#print axioms QuartPrimary.om_h
#print axioms QuartPrimary.fix_h
#print axioms QuartPrimary.sum_fst
#print axioms QuartPrimary.sum_snd
#print axioms QuartPrimary.fixed_sum
#print axioms QuartPrimary.pair
#print axioms QuartPrimary.sI_add
#print axioms QuartPrimary.sI_mul
#print axioms QuartPrimary.sI_neg
#print axioms QuartPrimary.f_eq
#print axioms QuartPrimary.dec1
#print axioms QuartPrimary.dec2
#print axioms QuartPrimary.RmI
#print axioms QuartPrimary.chi4_ne
#print axioms QuartPrimary.RpI
#print axioms QuartPrimary.sum_one
#print axioms QuartPrimary.sum_delta
#print axioms QuartPrimary.sum_RpI
#print axioms QuartPrimary.J_rho
#print axioms QuartPrimary.sum_RmI
#print axioms QuartPrimary.two_cancel
#print axioms QuartPrimary.sum_Ri
#print axioms QuartPrimary.sum_Ii
#print axioms QuartPrimary.h_ne
#print axioms QuartPrimary.f_h
#print axioms QuartPrimary.rho_real
#print axioms QuartPrimary.quart_mod4
#print axioms QuartPrimary.rho_sq
#print axioms QuartPrimary.two_eq
#print axioms QuartPrimary.rho_two
#print axioms QuartPrimary.rho_h
#print axioms QuartPrimary.quart_primary
