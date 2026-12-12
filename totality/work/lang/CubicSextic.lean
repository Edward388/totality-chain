/-
  lang/CubicSextic — T43, cycles 235–236: the exact Frobenius trace of every curve y² = x³ + D at p ≡ 1 (mod 3).

  p = 6n + 7, χ the cubic character (values in ℤ[ω]), ρ the quadratic character with values ±1 ∈ ℤ[ω] (rho3: Euler's criterion
  x^{(p−1)/2} = ±1), K = J(χ, ρ) = Σ_t χ(t)ρ(1 − t). With #{x³ = u} = 1 + χ(u) + χ̄(u) (FermatCubic.cube_count) and u = −Dt:
      sextic_sum    Σ_x ρ(x³ + D) = ρ(D) (z + z̄),  z = χ(−D) K        (D ≠ 0)
  so a_p(y² = x³ + D) = −ρ(D) Tr χ(−D) J(χ, ρ): the Hecke character of ℚ(√−3) attached to the sextic twist, for every D.
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.FermatCubic
import lang.CharSumGen

namespace CubicSextic

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius CubicChar JacobiSum JacobiNorm FermatCubic
open LibRing (castZ castN)

variable (n : Nat)

def rho3 (x : Zp (6 * n + 5 + 1)) : Int × Int :=
  if x = (ring (6 * n + 5 + 1)).zero then (0, 0) else if pw (ring (6 * n + 5 + 1)) x (3 * n + 3) = (ring (6 * n + 5 + 1)).one then (1, 0) else (-1, 0)

theorem two_ne : (ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).one (ring (6 * n + 5 + 1)).one ≠ (ring (6 * n + 5 + 1)).zero :=
  Eisen.two_ne_zero' (6 * n + 5) (by rw [show 6 * n + 5 = (6 * n + 3) + 2 by lib_nat]; exact Nat.le_add_left 2 _)

theorem m1_ne : (ring (6 * n + 5 + 1)).neg (ring (6 * n + 5 + 1)).one ≠ (ring (6 * n + 5 + 1)).one := fun e => two_ne n (by
  calc (ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).one (ring (6 * n + 5 + 1)).one = (ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).one ((ring (6 * n + 5 + 1)).neg (ring (6 * n + 5 + 1)).one) := by rw [e]
    _ = (ring (6 * n + 5 + 1)).zero := by lib_ring)

/-- Euler: x^{(p−1)/2} = ±1 for x ≠ 0. -/
theorem euler_pm (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (x : Zp (6 * n + 5 + 1)) (hx : x ≠ (ring (6 * n + 5 + 1)).zero) :
    pw (ring (6 * n + 5 + 1)) x (3 * n + 3) = (ring (6 * n + 5 + 1)).one ∨ pw (ring (6 * n + 5 + 1)) x (3 * n + 3) = (ring (6 * n + 5 + 1)).neg (ring (6 * n + 5 + 1)).one := by
  have h1 : (ring (6 * n + 5 + 1)).mul (pw (ring (6 * n + 5 + 1)) x (3 * n + 3)) (pw (ring (6 * n + 5 + 1)) x (3 * n + 3)) = (ring (6 * n + 5 + 1)).one := by
    rw [← HasseCM.pw_add', show 3 * n + 3 + (3 * n + 3) = 6 * n + 5 + 1 by lib_nat]; exact unit_pow (6 * n + 5) hpr x hx
  have h2 : (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).add (pw (ring (6 * n + 5 + 1)) x (3 * n + 3)) ((ring (6 * n + 5 + 1)).neg (ring (6 * n + 5 + 1)).one)) ((ring (6 * n + 5 + 1)).add (pw (ring (6 * n + 5 + 1)) x (3 * n + 3)) (ring (6 * n + 5 + 1)).one) = (ring (6 * n + 5 + 1)).zero := by
    rw [show (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).add (pw (ring (6 * n + 5 + 1)) x (3 * n + 3)) ((ring (6 * n + 5 + 1)).neg (ring (6 * n + 5 + 1)).one)) ((ring (6 * n + 5 + 1)).add (pw (ring (6 * n + 5 + 1)) x (3 * n + 3)) (ring (6 * n + 5 + 1)).one) = (ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).mul (pw (ring (6 * n + 5 + 1)) x (3 * n + 3)) (pw (ring (6 * n + 5 + 1)) x (3 * n + 3))) ((ring (6 * n + 5 + 1)).neg (ring (6 * n + 5 + 1)).one) by lib_ring, h1]; lib_ring
  cases nozd (6 * n + 5) hpr _ _ h2 with
  | inl e => exact Or.inl (eq_of_sub n _ _ e)
  | inr e => exact Or.inr (by calc pw (ring (6 * n + 5 + 1)) x (3 * n + 3) = (ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).add (pw (ring (6 * n + 5 + 1)) x (3 * n + 3)) (ring (6 * n + 5 + 1)).one) ((ring (6 * n + 5 + 1)).neg (ring (6 * n + 5 + 1)).one) := by lib_ring
                                _ = _ := by rw [e]; lib_ring)

theorem rho3_zero : rho3 n (ring (6 * n + 5 + 1)).zero = (0, 0) := by unfold rho3; rw [ite_pos' _ _ rfl]

theorem rho3_val (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (x : Zp (6 * n + 5 + 1)) (hx : x ≠ (ring (6 * n + 5 + 1)).zero) :
    (pw (ring (6 * n + 5 + 1)) x (3 * n + 3) = (ring (6 * n + 5 + 1)).one ∧ rho3 n x = (1, 0)) ∨ (pw (ring (6 * n + 5 + 1)) x (3 * n + 3) = (ring (6 * n + 5 + 1)).neg (ring (6 * n + 5 + 1)).one ∧ rho3 n x = (-1, 0)) := by
  unfold rho3; rw [ite_neg' _ _ hx]
  rcases euler_pm n hpr x hx with e | e
  · exact Or.inl ⟨e, ite_pos' _ _ e⟩
  · exact Or.inr ⟨e, ite_neg' _ _ (by rw [e]; exact m1_ne n)⟩

theorem rho3_p (z : Zp (6 * n + 5 + 1)) (hz : z ≠ (ring (6 * n + 5 + 1)).zero) (h : pw (ring (6 * n + 5 + 1)) z (3 * n + 3) = (ring (6 * n + 5 + 1)).one) : rho3 n z = (1, 0) := by
  unfold rho3; rw [ite_neg' _ _ hz, ite_pos' _ _ h]
theorem rho3_m (z : Zp (6 * n + 5 + 1)) (hz : z ≠ (ring (6 * n + 5 + 1)).zero) (h : pw (ring (6 * n + 5 + 1)) z (3 * n + 3) = (ring (6 * n + 5 + 1)).neg (ring (6 * n + 5 + 1)).one) : rho3 n z = (-1, 0) := by
  unfold rho3; rw [ite_neg' _ _ hz, ite_neg' _ _ (by rw [h]; exact m1_ne n)]

theorem rho3_mul (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (x y : Zp (6 * n + 5 + 1)) : rho3 n ((ring (6 * n + 5 + 1)).mul x y) = (Cyclo3.cyc3 LibInt.intR).mul (rho3 n x) (rho3 n y) := by
  by_cases hx : x = (ring (6 * n + 5 + 1)).zero
  · rw [hx, show (ring (6 * n + 5 + 1)).mul (ring (6 * n + 5 + 1)).zero y = (ring (6 * n + 5 + 1)).zero by lib_ring, rho3_zero]; show (Cyclo3.cyc3 LibInt.intR).zero = (Cyclo3.cyc3 LibInt.intR).mul (Cyclo3.cyc3 LibInt.intR).zero _; lib_ring
  by_cases hy : y = (ring (6 * n + 5 + 1)).zero
  · rw [hy, show (ring (6 * n + 5 + 1)).mul x (ring (6 * n + 5 + 1)).zero = (ring (6 * n + 5 + 1)).zero by lib_ring, rho3_zero]; show (Cyclo3.cyc3 LibInt.intR).zero = (Cyclo3.cyc3 LibInt.intR).mul _ (Cyclo3.cyc3 LibInt.intR).zero; lib_ring
  have hxy : (ring (6 * n + 5 + 1)).mul x y ≠ (ring (6 * n + 5 + 1)).zero := fun e => hy (cancel n hpr x y hx e)
  have hp : pw (ring (6 * n + 5 + 1)) ((ring (6 * n + 5 + 1)).mul x y) (3 * n + 3) = (ring (6 * n + 5 + 1)).mul (pw (ring (6 * n + 5 + 1)) x (3 * n + 3)) (pw (ring (6 * n + 5 + 1)) y (3 * n + 3)) := pw_mul (ring (6 * n + 5 + 1)) x y _
  rcases euler_pm n hpr x hx with ex | ex <;> rcases euler_pm n hpr y hy with ey | ey
  · rw [rho3_p n x hx ex, rho3_p n y hy ey, rho3_p n _ hxy (by rw [hp, ex, ey]; lib_ring)]; rfl
  · rw [rho3_p n x hx ex, rho3_m n y hy ey, rho3_m n _ hxy (by rw [hp, ex, ey]; lib_ring)]; rfl
  · rw [rho3_m n x hx ex, rho3_p n y hy ey, rho3_m n _ hxy (by rw [hp, ex, ey]; lib_ring)]; rfl
  · rw [rho3_m n x hx ex, rho3_m n y hy ey, rho3_p n _ hxy (by rw [hp, ex, ey]; lib_ring)]; rfl

theorem rho3_conj (x : Zp (6 * n + 5 + 1)) : cconj (rho3 n x) = rho3 n x := by
  unfold rho3
  by_cases h0 : x = (ring (6 * n + 5 + 1)).zero
  · rw [ite_pos' _ _ h0]; rfl
  · rw [ite_neg' _ _ h0]
    by_cases h1 : pw (ring (6 * n + 5 + 1)) x (3 * n + 3) = (ring (6 * n + 5 + 1)).one
    · rw [ite_pos' _ _ h1]; rfl
    · rw [ite_neg' _ _ h1]; rfl

/-- Σ_x ρ(x) = 0. -/
theorem rho3_sum (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) : sumK (Cyclo3.cyc3 LibInt.intR) (rho3 n) (LL n) = (Cyclo3.cyc3 LibInt.intR).zero := by
  match PowerSum.exists_nonroot (6 * n + 5) hpr (3 * n + 2) (by rw [show 6 * n + 5 = (3 * n + 2 + 1) + (3 * n + 2) by lib_nat]; exact Nat.le_add_right _ _) with
  | ⟨x0, hx0, hn⟩ =>
    have hr : rho3 n x0 = (-1, 0) := by
      rcases rho3_val n hpr x0 hx0 with ⟨e, _⟩ | ⟨_, e⟩
      · exact absurd e hn
      · exact e
    have hs : sumK (Cyclo3.cyc3 LibInt.intR) (rho3 n) (LL n) = (Cyclo3.cyc3 LibInt.intR).mul (rho3 n x0) (sumK (Cyclo3.cyc3 LibInt.intR) (rho3 n) (LL n)) := by
      have hsc : sumK (Cyclo3.cyc3 LibInt.intR) (fun x => rho3 n ((ring (6 * n + 5 + 1)).mul x0 x)) (LL n) = sumK (Cyclo3.cyc3 LibInt.intR) (rho3 n) (LL n) := CharSumGen.sum_scale (Cyclo3.cyc3 LibInt.intR) (6 * n + 4) hpr (rho3 n) x0 hx0
      rw [mul_sumK, ← hsc]
      exact sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun x => rho3_mul n hpr x0 x) _
    rw [hr] at hs
    generalize sumK (Cyclo3.cyc3 LibInt.intR) (rho3 n) (LL n) = S at hs ⊢
    match S, hs with
    | (s1, s2), hs =>
      have e1 : s1 = -1 * s1 + -(0 * s2) := congrArg Prod.fst hs
      have e2 : s2 = -1 * s2 + 0 * s1 + -(0 * s2) := congrArg Prod.snd hs
      have two0 : ∀ t : Int, 2 * t = 0 → t = 0 := fun t h2 => by
        cases LibInt.int_noZD _ _ h2 with
        | inl e => exact absurd e (fun e' => Nat.noConfusion (Int.ofNat.inj e'))
        | inr e => exact e
      have h1 : s1 = 0 := two0 s1 (by
        calc 2 * s1 = s1 + -(-1 * s1 + -(0 * s2)) := by lib_int
          _ = 0 := by rw [← e1]; lib_int)
      have h2 : s2 = 0 := two0 s2 (by
        calc 2 * s2 = s2 + -(-1 * s2 + 0 * s1 + -(0 * s2)) := by lib_int
          _ = 0 := by rw [← e2]; lib_int)
      rw [h1, h2]; rfl

/-! ## the sextic character sum -/

/-- K = J(χ, ρ) = Σ_t χ(t) ρ(1 − t). -/
def Kx (w : Zp (6 * n + 5 + 1)) : Int × Int := sumK (Cyclo3.cyc3 LibInt.intR) (fun t => (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w t) (rho3 n (om1 n t))) (LL n)

def Sx (D : Zp (6 * n + 5 + 1)) : Int × Int := sumK (Cyclo3.cyc3 LibInt.intR) (fun x => rho3 n ((ring (6 * n + 5 + 1)).add (cube n x) D)) (LL n)

theorem cb_cconj (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (x : Zp (6 * n + 5 + 1)) : cb n w x = cconj (chi3 n w x) :=
  (cb_eq n hpr w hw1 hw3 x).1.trans (cb_eq n hpr w hw1 hw3 x).2

/-- **Σ_x ρ(x³ + D) = ρ(D)(z + z̄), z = χ(−D) J(χ, ρ).** -/
theorem sextic_sum (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (D : Zp (6 * n + 5 + 1)) (hD : D ≠ (ring (6 * n + 5 + 1)).zero) :
    Sx n D = (Cyclo3.cyc3 LibInt.intR).mul (rho3 n D) ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w ((ring (6 * n + 5 + 1)).neg D)) (Kx n w)) (cconj ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w ((ring (6 * n + 5 + 1)).neg D)) (Kx n w)))) := by
  have hD' : (ring (6 * n + 5 + 1)).neg D ≠ (ring (6 * n + 5 + 1)).zero := fun e => hD (by calc D = (ring (6 * n + 5 + 1)).neg ((ring (6 * n + 5 + 1)).neg D) := by lib_ring
                                                         _ = (ring (6 * n + 5 + 1)).zero := by rw [e]; lib_ring)
  unfold Sx
  rw [FermatCubic.step2 n hpr w hw1 hw3 (fun a => rho3 n ((ring (6 * n + 5 + 1)).add a D))]
  have hexp : ∀ a, (Cyclo3.cyc3 LibInt.intR).mul (g3 n w a) (rho3 n ((ring (6 * n + 5 + 1)).add a D)) = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (rho3 n ((ring (6 * n + 5 + 1)).add a D)) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (rho3 n ((ring (6 * n + 5 + 1)).add a D)))) ((Cyclo3.cyc3 LibInt.intR).mul (cb n w a) (rho3 n ((ring (6 * n + 5 + 1)).add a D))) := fun a => by unfold g3; lib_ring
  rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ hexp, sumK_add, sumK_add]
  -- Σ ρ(a + D) = 0
  have S0 : sumK (Cyclo3.cyc3 LibInt.intR) (fun a => rho3 n ((ring (6 * n + 5 + 1)).add a D)) (LL n) = (Cyclo3.cyc3 LibInt.intR).zero := by
    rw [FiniteRecChain.reindex (Cyclo3.cyc3 LibInt.intR) (LL n) (CMInert.complete_allZ (6 * n + 5 + 1) (Cyclo3.cyc3 LibInt.intR)) (fun a => (ring (6 * n + 5 + 1)).add a D) (fun a => (ring (6 * n + 5 + 1)).add a ((ring (6 * n + 5 + 1)).neg D)) (fun x => by lib_ring) (fun y => by lib_ring) (rho3 n)]
    exact rho3_sum n hpr
  -- the scaling a = −D t
  have scale : ∀ F : Zp (6 * n + 5 + 1) → Int × Int, sumK (Cyclo3.cyc3 LibInt.intR) F (LL n) = sumK (Cyclo3.cyc3 LibInt.intR) (fun t => F ((ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).neg D) t)) (LL n) := fun F =>
    (CharSumGen.sum_scale (Cyclo3.cyc3 LibInt.intR) (6 * n + 4) hpr F ((ring (6 * n + 5 + 1)).neg D) hD').symm
  have S1 : sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (rho3 n ((ring (6 * n + 5 + 1)).add a D))) (LL n) = (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w ((ring (6 * n + 5 + 1)).neg D)) (rho3 n D)) (Kx n w) := by
    rw [scale, Kx, mul_sumK]
    exact sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun t => by
      rw [chi3_mul n hpr w hw1 hw3, show (ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).neg D) t) D = (ring (6 * n + 5 + 1)).mul D (om1 n t) by unfold om1; lib_ring, rho3_mul n hpr]
      lib_ring) _
  have S2 : sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul (cb n w a) (rho3 n ((ring (6 * n + 5 + 1)).add a D))) (LL n) = (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (cconj (chi3 n w ((ring (6 * n + 5 + 1)).neg D))) (rho3 n D)) (cconj (Kx n w)) := by
    rw [scale, Kx, cconj_sum, mul_sumK]
    exact sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun t => by
      rw [cb_mul n hpr w hw1 hw3, show (ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).neg D) t) D = (ring (6 * n + 5 + 1)).mul D (om1 n t) by unfold om1; lib_ring, rho3_mul n hpr,
        cconj_mul, rho3_conj, cb_cconj n hpr w hw1 hw3, cb_cconj n hpr w hw1 hw3]
      lib_ring) _
  rw [S0, S1, S2, cconj_mul]
  have hr : cconj (rho3 n D) = rho3 n D := rho3_conj n D
  lib_ring

end CubicSextic

#print axioms CubicSextic.two_ne
#print axioms CubicSextic.m1_ne
#print axioms CubicSextic.euler_pm
#print axioms CubicSextic.rho3_zero
#print axioms CubicSextic.rho3_val
#print axioms CubicSextic.rho3_p
#print axioms CubicSextic.rho3_m
#print axioms CubicSextic.rho3_mul
#print axioms CubicSextic.rho3_conj
#print axioms CubicSextic.rho3_sum
#print axioms CubicSextic.cb_cconj
#print axioms CubicSextic.sextic_sum
