/-
  lang/Sept3 — T49, cycle 773 (ℓ = 7, step 3): the septic Jacobi sum has norm p.

  p = 14n + 15, χ = Sept2.chi7 (values 0, ζ^i in ℤ[ζ₇]), ι(x) = x^(p−2), χ̄ = χ∘ι, ρ = χ², ρ̄ = ρ∘ι, conj ζ = ζ⁶ on ℤ[ζ₇].
  J = J(χ, χ) = Σ χ(t)χ(1 − t) (CharSumGen.Jp). In ℤ[ζ₇][C_p] (CharSumGen):
    g_χ ⋆ g_χ = J g_ρ,  g_χ̄ ⋆ g_χ̄ = J̄ g_ρ̄,  g_χ ⋆ g_χ̄ = X,  g_ρ ⋆ g_ρ̄ = X,  X ⋆ X = p X
  so J J̄ X = (g_χ g_χ̄)² = p X and, at ζ⁰, J · conj(J) = p:
    chi_iv          χ(x⁻¹) = conj χ(x)
    rho_sum, kill   Σ ρ = 0 (ζ^i S = S, 0 < i < 7 ⇒ S = 0)
    conv_X, E2gen   the two shapes of the convolutions
    conj7_mul       conj is multiplicative;  Jb_conj: J(χ̄, χ̄) = conj J(χ, χ)
    sept_norm      J · conj(J) = p in ℤ[ζ₇]
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.Sept2
import lang.CharSumGen
import lang.JacobiNorm

namespace Sept3

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob

variable (n : Nat)

def conj7 (z : Int × Int × Int × Int × Int × Int) : Int × Int × Int × Int × Int × Int := (z.1 + -z.2.1, -z.2.1, z.2.2.2.2.2 + -z.2.1, z.2.2.2.2.1 + -z.2.1, z.2.2.2.1 + -z.2.1, z.2.2.1 + -z.2.1)
def chib (w x : Zp (2 * (7 * n + 6) + 1 + 1)) : Int × Int × Int × Int × Int × Int := Sept2.chi7 n w (CharSumGen.iv (2 * (7 * n + 6)) x)
def rho (w x : Zp (2 * (7 * n + 6) + 1 + 1)) : Int × Int × Int × Int × Int × Int := (Cyclo7.cyc7 LibInt.intR).mul (Sept2.chi7 n w x) (Sept2.chi7 n w x)
def rhob (w x : Zp (2 * (7 * n + 6) + 1 + 1)) : Int × Int × Int × Int × Int × Int := rho n w (CharSumGen.iv (2 * (7 * n + 6)) x)

theorem chi_one (hpr : ∀ d, Dv d (2 * (7 * n + 6) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (7 * n + 6) + 1 + 1 + 1) (w : Zp (2 * (7 * n + 6) + 1 + 1)) (hw1 : w ≠ (ring (2 * (7 * n + 6) + 1 + 1)).one) (hw7 : (ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul w w) w) w) w) w) w = (ring (2 * (7 * n + 6) + 1 + 1)).one) : Sept2.chi7 n w (ring (2 * (7 * n + 6) + 1 + 1)).one = (Cyclo7.cyc7 LibInt.intR).one :=
  Sept2.val_of n hpr w hw1 hw7 (ring (2 * (7 * n + 6) + 1 + 1)).one (PowerSum.one_ne_zero' _) 0 (Nat.zero_lt_succ 6) (CubicChar.pw_one'' (ring (2 * (7 * n + 6) + 1 + 1)) _)

theorem neg1_ne : (ring (2 * (7 * n + 6) + 1 + 1)).neg (ring (2 * (7 * n + 6) + 1 + 1)).one ≠ (ring (2 * (7 * n + 6) + 1 + 1)).zero := fun e => PowerSum.one_ne_zero' (2 * (7 * n + 6) + 1) (by
  calc (ring (2 * (7 * n + 6) + 1 + 1)).one = (ring (2 * (7 * n + 6) + 1 + 1)).neg ((ring (2 * (7 * n + 6) + 1 + 1)).neg (ring (2 * (7 * n + 6) + 1 + 1)).one) := (neg_neg' (ring (2 * (7 * n + 6) + 1 + 1)) _).symm
    _ = (ring (2 * (7 * n + 6) + 1 + 1)).neg (ring (2 * (7 * n + 6) + 1 + 1)).zero := by rw [e]
    _ = (ring (2 * (7 * n + 6) + 1 + 1)).zero := by lib_ring)

/-- χ(x⁻¹) = conj χ(x). -/
theorem chi_iv (hpr : ∀ d, Dv d (2 * (7 * n + 6) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (7 * n + 6) + 1 + 1 + 1) (w : Zp (2 * (7 * n + 6) + 1 + 1)) (hw1 : w ≠ (ring (2 * (7 * n + 6) + 1 + 1)).one) (hw7 : (ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul w w) w) w) w) w) w = (ring (2 * (7 * n + 6) + 1 + 1)).one) (x : Zp (2 * (7 * n + 6) + 1 + 1)) : Sept2.chi7 n w (CharSumGen.iv (2 * (7 * n + 6)) x) = conj7 (Sept2.chi7 n w x) := by
  by_cases hx : x = (ring (2 * (7 * n + 6) + 1 + 1)).zero
  · rw [hx, CharSumGen.iv_zero, Sept2.chi7_zero]; rfl
  have h1 : (Cyclo7.cyc7 LibInt.intR).mul (Sept2.chi7 n w (CharSumGen.iv (2 * (7 * n + 6)) x)) (Sept2.chi7 n w x) = (Cyclo7.cyc7 LibInt.intR).one := by
    rw [← Sept2.chi7_mul n hpr w hw1 hw7, CharSumGen.iv_mul (2 * (7 * n + 6)) hpr x hx, chi_one n hpr w hw1 hw7]
  have h2 : (Cyclo7.cyc7 LibInt.intR).mul (conj7 (Sept2.chi7 n w x)) (Sept2.chi7 n w x) = (Cyclo7.cyc7 LibInt.intR).one := by
    match Sept2.exists_i n hpr w hw1 hw7 x hx with
    | ⟨i, hi, ei⟩ =>
      rw [Sept2.val_of n hpr w hw1 hw7 x hx i hi ei]
      match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
      | 4, _ => rfl
      | 5, _ => rfl
      | 6, _ => rfl
      | k + 7, hk => exact absurd hk (fun h => Nat.lt_irrefl 7 (Nat.lt_of_le_of_lt (Nat.le_add_left 7 k) h))
  calc Sept2.chi7 n w (CharSumGen.iv (2 * (7 * n + 6)) x) = (Cyclo7.cyc7 LibInt.intR).mul (Sept2.chi7 n w (CharSumGen.iv (2 * (7 * n + 6)) x)) ((Cyclo7.cyc7 LibInt.intR).mul (conj7 (Sept2.chi7 n w x)) (Sept2.chi7 n w x)) := by rw [h2]; lib_ring
    _ = (Cyclo7.cyc7 LibInt.intR).mul ((Cyclo7.cyc7 LibInt.intR).mul (Sept2.chi7 n w (CharSumGen.iv (2 * (7 * n + 6)) x)) (Sept2.chi7 n w x)) (conj7 (Sept2.chi7 n w x)) := by lib_ring
    _ = conj7 (Sept2.chi7 n w x) := by rw [h1]; lib_ring

theorem rho_mul (hpr : ∀ d, Dv d (2 * (7 * n + 6) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (7 * n + 6) + 1 + 1 + 1) (w : Zp (2 * (7 * n + 6) + 1 + 1)) (hw1 : w ≠ (ring (2 * (7 * n + 6) + 1 + 1)).one) (hw7 : (ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul w w) w) w) w) w) w = (ring (2 * (7 * n + 6) + 1 + 1)).one) (x y : Zp (2 * (7 * n + 6) + 1 + 1)) : rho n w ((ring (2 * (7 * n + 6) + 1 + 1)).mul x y) = (Cyclo7.cyc7 LibInt.intR).mul (rho n w x) (rho n w y) := by
  unfold rho; rw [Sept2.chi7_mul n hpr w hw1 hw7]; lib_ring
theorem chib_mul (hpr : ∀ d, Dv d (2 * (7 * n + 6) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (7 * n + 6) + 1 + 1 + 1) (w : Zp (2 * (7 * n + 6) + 1 + 1)) (hw1 : w ≠ (ring (2 * (7 * n + 6) + 1 + 1)).one) (hw7 : (ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul w w) w) w) w) w) w = (ring (2 * (7 * n + 6) + 1 + 1)).one) (x y : Zp (2 * (7 * n + 6) + 1 + 1)) : chib n w ((ring (2 * (7 * n + 6) + 1 + 1)).mul x y) = (Cyclo7.cyc7 LibInt.intR).mul (chib n w x) (chib n w y) := by
  unfold chib; rw [CharSumGen.iv_mulmul, Sept2.chi7_mul n hpr w hw1 hw7]
theorem rhob_mul (hpr : ∀ d, Dv d (2 * (7 * n + 6) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (7 * n + 6) + 1 + 1 + 1) (w : Zp (2 * (7 * n + 6) + 1 + 1)) (hw1 : w ≠ (ring (2 * (7 * n + 6) + 1 + 1)).one) (hw7 : (ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul w w) w) w) w) w) w = (ring (2 * (7 * n + 6) + 1 + 1)).one) (x y : Zp (2 * (7 * n + 6) + 1 + 1)) : rhob n w ((ring (2 * (7 * n + 6) + 1 + 1)).mul x y) = (Cyclo7.cyc7 LibInt.intR).mul (rhob n w x) (rhob n w y) := by
  unfold rhob; rw [CharSumGen.iv_mulmul, rho_mul n hpr w hw1 hw7]

/-- ζ^i S = S with 0 < i < 5 forces S = 0. -/
theorem kill (S : Int × Int × Int × Int × Int × Int) : ∀ i, i < 7 → i ≠ 0 → (Cyclo7.cyc7 LibInt.intR).mul (pw (Cyclo7.cyc7 LibInt.intR) Sept2.zeta i) S = S → S = (Cyclo7.cyc7 LibInt.intR).zero
  | 0, _, h0, _ => absurd rfl h0
  | 1, _, _, hre => by
    have h := Sept2.iter _ S hre 1
    rw [TwoPower.pwpow, show pw (Cyclo7.cyc7 LibInt.intR) Sept2.zeta (1 * 1) = Sept2.zeta from (Cyclo7.cyc7 LibInt.intR).one_mul Sept2.zeta] at h
    exact Sept2.zeta_fix7 S h
  | 2, _, _, hre => by
    have h := Sept2.iter _ S hre 4
    rw [TwoPower.pwpow, show pw (Cyclo7.cyc7 LibInt.intR) Sept2.zeta (2 * 4) = Sept2.zeta from (Sept2.zt_mod7 1 1).trans ((Cyclo7.cyc7 LibInt.intR).one_mul Sept2.zeta)] at h
    exact Sept2.zeta_fix7 S h
  | 3, _, _, hre => by
    have h := Sept2.iter _ S hre 5
    rw [TwoPower.pwpow, show pw (Cyclo7.cyc7 LibInt.intR) Sept2.zeta (3 * 5) = Sept2.zeta from (Sept2.zt_mod7 2 1).trans ((Cyclo7.cyc7 LibInt.intR).one_mul Sept2.zeta)] at h
    exact Sept2.zeta_fix7 S h
  | 4, _, _, hre => by
    have h := Sept2.iter _ S hre 2
    rw [TwoPower.pwpow, show pw (Cyclo7.cyc7 LibInt.intR) Sept2.zeta (4 * 2) = Sept2.zeta from (Sept2.zt_mod7 1 1).trans ((Cyclo7.cyc7 LibInt.intR).one_mul Sept2.zeta)] at h
    exact Sept2.zeta_fix7 S h
  | 5, _, _, hre => by
    have h := Sept2.iter _ S hre 3
    rw [TwoPower.pwpow, show pw (Cyclo7.cyc7 LibInt.intR) Sept2.zeta (5 * 3) = Sept2.zeta from (Sept2.zt_mod7 2 1).trans ((Cyclo7.cyc7 LibInt.intR).one_mul Sept2.zeta)] at h
    exact Sept2.zeta_fix7 S h
  | 6, _, _, hre => by
    have h := Sept2.iter _ S hre 6
    rw [TwoPower.pwpow, show pw (Cyclo7.cyc7 LibInt.intR) Sept2.zeta (6 * 6) = Sept2.zeta from (Sept2.zt_mod7 5 1).trans ((Cyclo7.cyc7 LibInt.intR).one_mul Sept2.zeta)] at h
    exact Sept2.zeta_fix7 S h
  | k + 7, hk, _, _ => absurd hk (fun h => Nat.lt_irrefl 7 (Nat.lt_of_le_of_lt (Nat.le_add_left 7 k) h))

theorem rho_sum (hpr : ∀ d, Dv d (2 * (7 * n + 6) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (7 * n + 6) + 1 + 1 + 1) (w : Zp (2 * (7 * n + 6) + 1 + 1)) (hw1 : w ≠ (ring (2 * (7 * n + 6) + 1 + 1)).one) (hw7 : (ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul w w) w) w) w) w) w = (ring (2 * (7 * n + 6) + 1 + 1)).one) : sumK (Cyclo7.cyc7 LibInt.intR) (rho n w) (CharSumGen.LL (2 * (7 * n + 6))) = (Cyclo7.cyc7 LibInt.intR).zero := by
  match PowerSum.exists_nonroot (2 * (7 * n + 6) + 1) hpr (2 * n + 1) (by rw [show 2 * (7 * n + 6) + 1 = (2 * n + 1 + 1) + (12 * n + 11) by lib_nat]; exact Nat.le_add_right _ _) with
  | ⟨x0, hx0, hn⟩ =>
    have hre := CharSumGen.sum_scale (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) hpr (rho n w) x0 hx0
    have e : sumK (Cyclo7.cyc7 LibInt.intR) (fun x => rho n w ((ring (2 * (7 * n + 6) + 1 + 1)).mul x0 x)) (CharSumGen.LL (2 * (7 * n + 6))) = (Cyclo7.cyc7 LibInt.intR).mul (rho n w x0) (sumK (Cyclo7.cyc7 LibInt.intR) (rho n w) (CharSumGen.LL (2 * (7 * n + 6)))) := by
      rw [mul_sumK]; exact sumK_ext (Cyclo7.cyc7 LibInt.intR) _ _ (fun x => rho_mul n hpr w hw1 hw7 x0 x) _
    have hre' : (Cyclo7.cyc7 LibInt.intR).mul (rho n w x0) (sumK (Cyclo7.cyc7 LibInt.intR) (rho n w) (CharSumGen.LL (2 * (7 * n + 6)))) = sumK (Cyclo7.cyc7 LibInt.intR) (rho n w) (CharSumGen.LL (2 * (7 * n + 6))) := e.symm.trans hre
    generalize sumK (Cyclo7.cyc7 LibInt.intR) (rho n w) (CharSumGen.LL (2 * (7 * n + 6))) = S at hre' ⊢
    match Sept2.exists_i n hpr w hw1 hw7 x0 hx0 with
    | ⟨i, hi, ei⟩ =>
      have hr : rho n w x0 = pw (Cyclo7.cyc7 LibInt.intR) Sept2.zeta (i + i) := by
        unfold rho; rw [Sept2.val_of n hpr w hw1 hw7 x0 hx0 i hi ei, HasseCM.pw_add']
      rw [hr] at hre'
      match i, hi with
      | 0, _ => exact absurd ei hn
      | 1, _ =>
        exact kill S 2 (show 2 < 7 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.le_add_right (2 + 1) 4)) (fun e => Nat.noConfusion e) hre'
      | 2, _ =>
        exact kill S 4 (show 4 < 7 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 4) (Nat.le_add_right (4 + 1) 2)) (fun e => Nat.noConfusion e) hre'
      | 3, _ =>
        exact kill S 6 (show 6 < 7 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 6) (Nat.le_add_right (6 + 1) 0)) (fun e => Nat.noConfusion e) hre'
      | 4, _ =>
        rw [show pw (Cyclo7.cyc7 LibInt.intR) Sept2.zeta (4 + 4) = pw (Cyclo7.cyc7 LibInt.intR) Sept2.zeta 1 from Sept2.zt_mod7 1 1] at hre'
        exact kill S 1 (show 1 < 7 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_add_right (1 + 1) 5)) (fun e => Nat.noConfusion e) hre'
      | 5, _ =>
        rw [show pw (Cyclo7.cyc7 LibInt.intR) Sept2.zeta (5 + 5) = pw (Cyclo7.cyc7 LibInt.intR) Sept2.zeta 3 from Sept2.zt_mod7 1 3] at hre'
        exact kill S 3 (show 3 < 7 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 3) (Nat.le_add_right (3 + 1) 3)) (fun e => Nat.noConfusion e) hre'
      | 6, _ =>
        rw [show pw (Cyclo7.cyc7 LibInt.intR) Sept2.zeta (6 + 6) = pw (Cyclo7.cyc7 LibInt.intR) Sept2.zeta 5 from Sept2.zt_mod7 1 5] at hre'
        exact kill S 5 (show 5 < 7 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 5) (Nat.le_add_right (5 + 1) 1)) (fun e => Nat.noConfusion e) hre'
      | k + 7, hk => exact absurd hk (fun h => Nat.lt_irrefl 7 (Nat.lt_of_le_of_lt (Nat.le_add_left 7 k) h))

theorem chib_sum (hpr : ∀ d, Dv d (2 * (7 * n + 6) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (7 * n + 6) + 1 + 1 + 1) (w : Zp (2 * (7 * n + 6) + 1 + 1)) (hw1 : w ≠ (ring (2 * (7 * n + 6) + 1 + 1)).one) (hw7 : (ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul w w) w) w) w) w) w = (ring (2 * (7 * n + 6) + 1 + 1)).one) : sumK (Cyclo7.cyc7 LibInt.intR) (chib n w) (CharSumGen.LL (2 * (7 * n + 6))) = (Cyclo7.cyc7 LibInt.intR).zero :=
  (reindex (Cyclo7.cyc7 LibInt.intR) _ (CMInert.complete_allZ (2 * (7 * n + 6) + 1 + 1) (Cyclo7.cyc7 LibInt.intR)) (CharSumGen.iv (2 * (7 * n + 6))) (CharSumGen.iv (2 * (7 * n + 6))) (CharSumGen.iv_iv (2 * (7 * n + 6)) hpr) (CharSumGen.iv_iv (2 * (7 * n + 6)) hpr) (Sept2.chi7 n w)).trans (Sept2.chi7_sum n hpr w hw1 hw7)
theorem rhob_sum (hpr : ∀ d, Dv d (2 * (7 * n + 6) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (7 * n + 6) + 1 + 1 + 1) (w : Zp (2 * (7 * n + 6) + 1 + 1)) (hw1 : w ≠ (ring (2 * (7 * n + 6) + 1 + 1)).one) (hw7 : (ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul w w) w) w) w) w) w = (ring (2 * (7 * n + 6) + 1 + 1)).one) : sumK (Cyclo7.cyc7 LibInt.intR) (rhob n w) (CharSumGen.LL (2 * (7 * n + 6))) = (Cyclo7.cyc7 LibInt.intR).zero :=
  (reindex (Cyclo7.cyc7 LibInt.intR) _ (CMInert.complete_allZ (2 * (7 * n + 6) + 1 + 1) (Cyclo7.cyc7 LibInt.intR)) (CharSumGen.iv (2 * (7 * n + 6))) (CharSumGen.iv (2 * (7 * n + 6))) (CharSumGen.iv_iv (2 * (7 * n + 6)) hpr) (CharSumGen.iv_iv (2 * (7 * n + 6)) hpr) (rho n w)).trans (rho_sum n hpr w hw1 hw7)

theorem chib_one (hpr : ∀ d, Dv d (2 * (7 * n + 6) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (7 * n + 6) + 1 + 1 + 1) (w : Zp (2 * (7 * n + 6) + 1 + 1)) (hw1 : w ≠ (ring (2 * (7 * n + 6) + 1 + 1)).one) (hw7 : (ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul w w) w) w) w) w) w = (ring (2 * (7 * n + 6) + 1 + 1)).one) : chib n w (ring (2 * (7 * n + 6) + 1 + 1)).one = (Cyclo7.cyc7 LibInt.intR).one := by
  unfold chib; rw [show CharSumGen.iv (2 * (7 * n + 6)) (ring (2 * (7 * n + 6) + 1 + 1)).one = (ring (2 * (7 * n + 6) + 1 + 1)).one from CubicChar.pw_one'' (ring (2 * (7 * n + 6) + 1 + 1)) _, chi_one n hpr w hw1 hw7]
theorem chib_zero (w : Zp (2 * (7 * n + 6) + 1 + 1)) : chib n w (ring (2 * (7 * n + 6) + 1 + 1)).zero = (Cyclo7.cyc7 LibInt.intR).zero := by unfold chib; rw [CharSumGen.iv_zero, Sept2.chi7_zero]
theorem rho_one (hpr : ∀ d, Dv d (2 * (7 * n + 6) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (7 * n + 6) + 1 + 1 + 1) (w : Zp (2 * (7 * n + 6) + 1 + 1)) (hw1 : w ≠ (ring (2 * (7 * n + 6) + 1 + 1)).one) (hw7 : (ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul w w) w) w) w) w) w = (ring (2 * (7 * n + 6) + 1 + 1)).one) : rho n w (ring (2 * (7 * n + 6) + 1 + 1)).one = (Cyclo7.cyc7 LibInt.intR).one := by unfold rho; rw [chi_one n hpr w hw1 hw7]; lib_ring
theorem rho_zero (w : Zp (2 * (7 * n + 6) + 1 + 1)) : rho n w (ring (2 * (7 * n + 6) + 1 + 1)).zero = (Cyclo7.cyc7 LibInt.intR).zero := by unfold rho; rw [Sept2.chi7_zero]; lib_ring
theorem rhob_one (hpr : ∀ d, Dv d (2 * (7 * n + 6) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (7 * n + 6) + 1 + 1 + 1) (w : Zp (2 * (7 * n + 6) + 1 + 1)) (hw1 : w ≠ (ring (2 * (7 * n + 6) + 1 + 1)).one) (hw7 : (ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul w w) w) w) w) w) w = (ring (2 * (7 * n + 6) + 1 + 1)).one) : rhob n w (ring (2 * (7 * n + 6) + 1 + 1)).one = (Cyclo7.cyc7 LibInt.intR).one := by
  unfold rhob; rw [show CharSumGen.iv (2 * (7 * n + 6)) (ring (2 * (7 * n + 6) + 1 + 1)).one = (ring (2 * (7 * n + 6) + 1 + 1)).one from CubicChar.pw_one'' (ring (2 * (7 * n + 6) + 1 + 1)) _, rho_one n hpr w hw1 hw7]
theorem rhob_zero (w : Zp (2 * (7 * n + 6) + 1 + 1)) : rhob n w (ring (2 * (7 * n + 6) + 1 + 1)).zero = (Cyclo7.cyc7 LibInt.intR).zero := by unfold rhob; rw [CharSumGen.iv_zero, rho_zero]

theorem chib_neg1 (hpr : ∀ d, Dv d (2 * (7 * n + 6) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (7 * n + 6) + 1 + 1 + 1) (w : Zp (2 * (7 * n + 6) + 1 + 1)) (hw1 : w ≠ (ring (2 * (7 * n + 6) + 1 + 1)).one) (hw7 : (ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul w w) w) w) w) w) w = (ring (2 * (7 * n + 6) + 1 + 1)).one) : chib n w ((ring (2 * (7 * n + 6) + 1 + 1)).neg (ring (2 * (7 * n + 6) + 1 + 1)).one) = (Cyclo7.cyc7 LibInt.intR).one := by
  calc chib n w ((ring (2 * (7 * n + 6) + 1 + 1)).neg (ring (2 * (7 * n + 6) + 1 + 1)).one) = (Cyclo7.cyc7 LibInt.intR).mul (chib n w ((ring (2 * (7 * n + 6) + 1 + 1)).neg (ring (2 * (7 * n + 6) + 1 + 1)).one)) (Sept2.chi7 n w ((ring (2 * (7 * n + 6) + 1 + 1)).neg (ring (2 * (7 * n + 6) + 1 + 1)).one)) := by rw [Sept2.chi7_neg1 n hpr w hw1 hw7]; lib_ring
    _ = Sept2.chi7 n w ((ring (2 * (7 * n + 6) + 1 + 1)).mul (CharSumGen.iv (2 * (7 * n + 6)) ((ring (2 * (7 * n + 6) + 1 + 1)).neg (ring (2 * (7 * n + 6) + 1 + 1)).one)) ((ring (2 * (7 * n + 6) + 1 + 1)).neg (ring (2 * (7 * n + 6) + 1 + 1)).one)) := by unfold chib; rw [Sept2.chi7_mul n hpr w hw1 hw7]
    _ = (Cyclo7.cyc7 LibInt.intR).one := by rw [CharSumGen.iv_mul (2 * (7 * n + 6)) hpr _ (neg1_ne n), chi_one n hpr w hw1 hw7]
theorem rhob_neg1 (hpr : ∀ d, Dv d (2 * (7 * n + 6) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (7 * n + 6) + 1 + 1 + 1) (w : Zp (2 * (7 * n + 6) + 1 + 1)) (hw1 : w ≠ (ring (2 * (7 * n + 6) + 1 + 1)).one) (hw7 : (ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul w w) w) w) w) w) w = (ring (2 * (7 * n + 6) + 1 + 1)).one) : rhob n w ((ring (2 * (7 * n + 6) + 1 + 1)).neg (ring (2 * (7 * n + 6) + 1 + 1)).one) = (Cyclo7.cyc7 LibInt.intR).one := by
  show (Cyclo7.cyc7 LibInt.intR).mul (chib n w ((ring (2 * (7 * n + 6) + 1 + 1)).neg (ring (2 * (7 * n + 6) + 1 + 1)).one)) (chib n w ((ring (2 * (7 * n + 6) + 1 + 1)).neg (ring (2 * (7 * n + 6) + 1 + 1)).one)) = (Cyclo7.cyc7 LibInt.intR).one
  rw [chib_neg1 n hpr w hw1 hw7]; lib_ring

theorem gt_sq (ψ : Zp (2 * (7 * n + 6) + 1 + 1) → Int × Int × Int × Int × Int × Int) (c : Zp (2 * (7 * n + 6) + 1 + 1)) :
    gt (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (gmul (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (CharSumGen.Gv (2 * (7 * n + 6)) (ψ)) (CharSumGen.Gv (2 * (7 * n + 6)) (ψ))) c = sumK (Cyclo7.cyc7 LibInt.intR) (fun a => (Cyclo7.cyc7 LibInt.intR).mul (ψ a) (ψ ((ring (2 * (7 * n + 6) + 1 + 1)).add c ((ring (2 * (7 * n + 6) + 1 + 1)).neg a)))) (CharSumGen.LL (2 * (7 * n + 6))) := by
  rw [gt_mul]; exact sumK_ext (Cyclo7.cyc7 LibInt.intR) _ _ (fun a => by unfold CharSumGen.Gv; rw [gt_tb, gt_tb]) _

/-- the X-shape of ψ ⋆ ψ' when ψ'(b) = ψ(b⁻¹). -/
theorem conv_X (hpr : ∀ d, Dv d (2 * (7 * n + 6) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (7 * n + 6) + 1 + 1 + 1) (ψ ψ' : Zp (2 * (7 * n + 6) + 1 + 1) → Int × Int × Int × Int × Int × Int) (hm : ∀ x y, ψ ((ring (2 * (7 * n + 6) + 1 + 1)).mul x y) = (Cyclo7.cyc7 LibInt.intR).mul (ψ x) (ψ y)) (hm' : ∀ x y, ψ' ((ring (2 * (7 * n + 6) + 1 + 1)).mul x y) = (Cyclo7.cyc7 LibInt.intR).mul (ψ' x) (ψ' y))
    (h1 : ψ (ring (2 * (7 * n + 6) + 1 + 1)).one = (Cyclo7.cyc7 LibInt.intR).one) (h0 : ψ (ring (2 * (7 * n + 6) + 1 + 1)).zero = (Cyclo7.cyc7 LibInt.intR).zero) (hs : sumK (Cyclo7.cyc7 LibInt.intR) ψ (CharSumGen.LL (2 * (7 * n + 6))) = (Cyclo7.cyc7 LibInt.intR).zero) (hiv : ∀ b, ψ' b = ψ (CharSumGen.iv (2 * (7 * n + 6)) b)) :
    gmul (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (CharSumGen.Gv (2 * (7 * n + 6)) (ψ)) (CharSumGen.Gv (2 * (7 * n + 6)) (ψ')) = gmul (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (mono (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (ring (2 * (7 * n + 6) + 1 + 1)).zero (ψ' ((ring (2 * (7 * n + 6) + 1 + 1)).neg (ring (2 * (7 * n + 6) + 1 + 1)).one))) (CharSumGen.Xv (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6))) :=
  ext (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) _ _ (fun c => by
    rw [CharSumGen.conv_D (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) ψ ψ' hm' c, JacobiNorm.mono0_mulg, CharSumGen.gt_X]
    rw [sumK_ext (Cyclo7.cyc7 LibInt.intR) _ _ (fun b => by rw [hiv b])]
    by_cases hc : c = (ring (2 * (7 * n + 6) + 1 + 1)).zero
    · rw [hc]
      rw [sumK_ext (Cyclo7.cyc7 LibInt.intR) _ _ (fun b => by rw [(ring (2 * (7 * n + 6) + 1 + 1)).zero_add]), CharSumGen.D_zero (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) hpr ψ hm h1 h0]
      unfold delta; rw [ite_pos' _ _ rfl]; lib_ring
    · rw [CharSumGen.D_ne (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) hpr ψ hm h1 h0 hs c hc]
      unfold delta; rw [ite_neg' _ _ hc]; lib_ring)

theorem E2gen (hpr : ∀ d, Dv d (2 * (7 * n + 6) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (7 * n + 6) + 1 + 1 + 1) (ψ : Zp (2 * (7 * n + 6) + 1 + 1) → Int × Int × Int × Int × Int × Int) (hm : ∀ x y, ψ ((ring (2 * (7 * n + 6) + 1 + 1)).mul x y) = (Cyclo7.cyc7 LibInt.intR).mul (ψ x) (ψ y)) (r : Zp (2 * (7 * n + 6) + 1 + 1) → Int × Int × Int × Int × Int × Int)
    (hr : ∀ c, (Cyclo7.cyc7 LibInt.intR).mul (ψ c) (ψ c) = r c) (hr0 : r (ring (2 * (7 * n + 6) + 1 + 1)).zero = (Cyclo7.cyc7 LibInt.intR).zero) (hsr : sumK (Cyclo7.cyc7 LibInt.intR) r (CharSumGen.LL (2 * (7 * n + 6))) = (Cyclo7.cyc7 LibInt.intR).zero) :
    gmul (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (CharSumGen.Gv (2 * (7 * n + 6)) (ψ)) (CharSumGen.Gv (2 * (7 * n + 6)) (ψ)) = gmul (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (mono (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (ring (2 * (7 * n + 6) + 1 + 1)).zero ((CharSumGen.Jp (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) (ψ)))) (CharSumGen.Gv (2 * (7 * n + 6)) (r)) :=
  ext (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) _ _ (fun c => by
    rw [gt_sq, JacobiNorm.mono0_mulg]
    unfold CharSumGen.Gv; rw [gt_tb]
    by_cases hc : c = (ring (2 * (7 * n + 6) + 1 + 1)).zero
    · rw [hc, CharSumGen.S_zero (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) ψ hm, hr0, sumK_ext (Cyclo7.cyc7 LibInt.intR) _ _ hr, hsr]; lib_ring
    · rw [CharSumGen.S_ne (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) hpr ψ hm c hc, hr]; lib_ring)

theorem E1 (hpr : ∀ d, Dv d (2 * (7 * n + 6) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (7 * n + 6) + 1 + 1 + 1) (w : Zp (2 * (7 * n + 6) + 1 + 1)) (hw1 : w ≠ (ring (2 * (7 * n + 6) + 1 + 1)).one) (hw7 : (ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul w w) w) w) w) w) w = (ring (2 * (7 * n + 6) + 1 + 1)).one) : gmul (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (CharSumGen.Gv (2 * (7 * n + 6)) ((Sept2.chi7 n w))) (CharSumGen.Gv (2 * (7 * n + 6)) ((chib n w))) = gmul (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (mono (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (ring (2 * (7 * n + 6) + 1 + 1)).zero (chib n w ((ring (2 * (7 * n + 6) + 1 + 1)).neg (ring (2 * (7 * n + 6) + 1 + 1)).one))) (CharSumGen.Xv (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6))) :=
  conv_X n hpr _ _ (Sept2.chi7_mul n hpr w hw1 hw7) (chib_mul n hpr w hw1 hw7) (chi_one n hpr w hw1 hw7) (Sept2.chi7_zero n w) (Sept2.chi7_sum n hpr w hw1 hw7) (fun _ => rfl)

theorem E4 (hpr : ∀ d, Dv d (2 * (7 * n + 6) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (7 * n + 6) + 1 + 1 + 1) (w : Zp (2 * (7 * n + 6) + 1 + 1)) (hw1 : w ≠ (ring (2 * (7 * n + 6) + 1 + 1)).one) (hw7 : (ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul w w) w) w) w) w) w = (ring (2 * (7 * n + 6) + 1 + 1)).one) : gmul (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (CharSumGen.Gv (2 * (7 * n + 6)) ((rho n w))) (CharSumGen.Gv (2 * (7 * n + 6)) ((rhob n w))) = gmul (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (mono (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (ring (2 * (7 * n + 6) + 1 + 1)).zero ((Cyclo7.cyc7 LibInt.intR).one)) (CharSumGen.Xv (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6))) := by
  rw [conv_X n hpr _ _ (rho_mul n hpr w hw1 hw7) (rhob_mul n hpr w hw1 hw7) (rho_one n hpr w hw1 hw7) (rho_zero n w) (rho_sum n hpr w hw1 hw7) (fun _ => rfl), rhob_neg1 n hpr w hw1 hw7]

theorem conj7_mul : ∀ x y : Int × Int × Int × Int × Int × Int, conj7 ((Cyclo7.cyc7 LibInt.intR).mul x y) = (Cyclo7.cyc7 LibInt.intR).mul (conj7 x) (conj7 y)
  | (a0, a1, a2, a3, a4, a5), (b0, b1, b2, b3, b4, b5) => by
    apply Prod.ext
    · show ((((a0 * b0) + ((((a2 * b5) + (a3 * b4)) + (a4 * b3)) + (a5 * b2))) + (-(((((a1 * b5) + (a2 * b4)) + (a3 * b3)) + (a4 * b2)) + (a5 * b1)))) + (-((((a0 * b1) + (a1 * b0)) + (((a3 * b5) + (a4 * b4)) + (a5 * b3))) + (-(((((a1 * b5) + (a2 * b4)) + (a3 * b3)) + (a4 * b2)) + (a5 * b1)))))) = ((((a0 + (-a1)) * (b0 + (-b1))) + (((((a5 + (-a1)) * (b2 + (-b1))) + ((a4 + (-a1)) * (b3 + (-b1)))) + ((a3 + (-a1)) * (b4 + (-b1)))) + ((a2 + (-a1)) * (b5 + (-b1))))) + (-((((((-a1) * (b2 + (-b1))) + ((a5 + (-a1)) * (b3 + (-b1)))) + ((a4 + (-a1)) * (b4 + (-b1)))) + ((a3 + (-a1)) * (b5 + (-b1)))) + ((a2 + (-a1)) * (-b1)))))
      lib_int
    apply Prod.ext
    · show (-((((a0 * b1) + (a1 * b0)) + (((a3 * b5) + (a4 * b4)) + (a5 * b3))) + (-(((((a1 * b5) + (a2 * b4)) + (a3 * b3)) + (a4 * b2)) + (a5 * b1))))) = (((((a0 + (-a1)) * (-b1)) + ((-a1) * (b0 + (-b1)))) + ((((a4 + (-a1)) * (b2 + (-b1))) + ((a3 + (-a1)) * (b3 + (-b1)))) + ((a2 + (-a1)) * (b4 + (-b1))))) + (-((((((-a1) * (b2 + (-b1))) + ((a5 + (-a1)) * (b3 + (-b1)))) + ((a4 + (-a1)) * (b4 + (-b1)))) + ((a3 + (-a1)) * (b5 + (-b1)))) + ((a2 + (-a1)) * (-b1)))))
      lib_int
    apply Prod.ext
    · show ((((((((a0 * b5) + (a1 * b4)) + (a2 * b3)) + (a3 * b2)) + (a4 * b1)) + (a5 * b0)) + (-(((((a1 * b5) + (a2 * b4)) + (a3 * b3)) + (a4 * b2)) + (a5 * b1)))) + (-((((a0 * b1) + (a1 * b0)) + (((a3 * b5) + (a4 * b4)) + (a5 * b3))) + (-(((((a1 * b5) + (a2 * b4)) + (a3 * b3)) + (a4 * b2)) + (a5 * b1)))))) = ((((((a0 + (-a1)) * (b5 + (-b1))) + ((-a1) * (-b1))) + ((a5 + (-a1)) * (b0 + (-b1)))) + (((a3 + (-a1)) * (b2 + (-b1))) + ((a2 + (-a1)) * (b3 + (-b1))))) + (-((((((-a1) * (b2 + (-b1))) + ((a5 + (-a1)) * (b3 + (-b1)))) + ((a4 + (-a1)) * (b4 + (-b1)))) + ((a3 + (-a1)) * (b5 + (-b1)))) + ((a2 + (-a1)) * (-b1)))))
      lib_int
    apply Prod.ext
    · show (((((((a0 * b4) + (a1 * b3)) + (a2 * b2)) + (a3 * b1)) + (a4 * b0)) + (-(((((a1 * b5) + (a2 * b4)) + (a3 * b3)) + (a4 * b2)) + (a5 * b1)))) + (-((((a0 * b1) + (a1 * b0)) + (((a3 * b5) + (a4 * b4)) + (a5 * b3))) + (-(((((a1 * b5) + (a2 * b4)) + (a3 * b3)) + (a4 * b2)) + (a5 * b1)))))) = (((((((a0 + (-a1)) * (b4 + (-b1))) + ((-a1) * (b5 + (-b1)))) + ((a5 + (-a1)) * (-b1))) + ((a4 + (-a1)) * (b0 + (-b1)))) + ((a2 + (-a1)) * (b2 + (-b1)))) + (-((((((-a1) * (b2 + (-b1))) + ((a5 + (-a1)) * (b3 + (-b1)))) + ((a4 + (-a1)) * (b4 + (-b1)))) + ((a3 + (-a1)) * (b5 + (-b1)))) + ((a2 + (-a1)) * (-b1)))))
      lib_int
    apply Prod.ext
    · show (((((((a0 * b3) + (a1 * b2)) + (a2 * b1)) + (a3 * b0)) + (a5 * b5)) + (-(((((a1 * b5) + (a2 * b4)) + (a3 * b3)) + (a4 * b2)) + (a5 * b1)))) + (-((((a0 * b1) + (a1 * b0)) + (((a3 * b5) + (a4 * b4)) + (a5 * b3))) + (-(((((a1 * b5) + (a2 * b4)) + (a3 * b3)) + (a4 * b2)) + (a5 * b1)))))) = (((((((a0 + (-a1)) * (b3 + (-b1))) + ((-a1) * (b4 + (-b1)))) + ((a5 + (-a1)) * (b5 + (-b1)))) + ((a4 + (-a1)) * (-b1))) + ((a3 + (-a1)) * (b0 + (-b1)))) + (-((((((-a1) * (b2 + (-b1))) + ((a5 + (-a1)) * (b3 + (-b1)))) + ((a4 + (-a1)) * (b4 + (-b1)))) + ((a3 + (-a1)) * (b5 + (-b1)))) + ((a2 + (-a1)) * (-b1)))))
      lib_int
    · show ((((((a0 * b2) + (a1 * b1)) + (a2 * b0)) + ((a4 * b5) + (a5 * b4))) + (-(((((a1 * b5) + (a2 * b4)) + (a3 * b3)) + (a4 * b2)) + (a5 * b1)))) + (-((((a0 * b1) + (a1 * b0)) + (((a3 * b5) + (a4 * b4)) + (a5 * b3))) + (-(((((a1 * b5) + (a2 * b4)) + (a3 * b3)) + (a4 * b2)) + (a5 * b1)))))) = ((((((((a0 + (-a1)) * (b2 + (-b1))) + ((-a1) * (b3 + (-b1)))) + ((a5 + (-a1)) * (b4 + (-b1)))) + ((a4 + (-a1)) * (b5 + (-b1)))) + ((a3 + (-a1)) * (-b1))) + ((a2 + (-a1)) * (b0 + (-b1)))) + (-((((((-a1) * (b2 + (-b1))) + ((a5 + (-a1)) * (b3 + (-b1)))) + ((a4 + (-a1)) * (b4 + (-b1)))) + ((a3 + (-a1)) * (b5 + (-b1)))) + ((a2 + (-a1)) * (-b1)))))
      lib_int

theorem conj7_add : ∀ x y : Int × Int × Int × Int × Int × Int, conj7 ((Cyclo7.cyc7 LibInt.intR).add x y) = (Cyclo7.cyc7 LibInt.intR).add (conj7 x) (conj7 y)
  | (a0, a1, a2, a3, a4, a5), (b0, b1, b2, b3, b4, b5) => by
    apply Prod.ext
    · show ((a0 + b0) + (-(a1 + b1))) = ((a0 + (-a1)) + (b0 + (-b1)))
      lib_int
    apply Prod.ext
    · show (-(a1 + b1)) = ((-a1) + (-b1))
      lib_int
    apply Prod.ext
    · show ((a5 + b5) + (-(a1 + b1))) = ((a5 + (-a1)) + (b5 + (-b1)))
      lib_int
    apply Prod.ext
    · show ((a4 + b4) + (-(a1 + b1))) = ((a4 + (-a1)) + (b4 + (-b1)))
      lib_int
    apply Prod.ext
    · show ((a3 + b3) + (-(a1 + b1))) = ((a3 + (-a1)) + (b3 + (-b1)))
      lib_int
    · show ((a2 + b2) + (-(a1 + b1))) = ((a2 + (-a1)) + (b2 + (-b1)))
      lib_int

theorem conj7_sum {A' : Type} (f : A' → Int × Int × Int × Int × Int × Int) : ∀ l : List A', conj7 (sumK (Cyclo7.cyc7 LibInt.intR) f l) = sumK (Cyclo7.cyc7 LibInt.intR) (fun a => conj7 (f a)) l
  | [] => rfl
  | a :: l => by
    show conj7 ((Cyclo7.cyc7 LibInt.intR).add (f a) (sumK (Cyclo7.cyc7 LibInt.intR) f l)) = (Cyclo7.cyc7 LibInt.intR).add (conj7 (f a)) (sumK (Cyclo7.cyc7 LibInt.intR) (fun a => conj7 (f a)) l)
    rw [conj7_add, conj7_sum f l]

theorem Jb_conj (hpr : ∀ d, Dv d (2 * (7 * n + 6) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (7 * n + 6) + 1 + 1 + 1) (w : Zp (2 * (7 * n + 6) + 1 + 1)) (hw1 : w ≠ (ring (2 * (7 * n + 6) + 1 + 1)).one) (hw7 : (ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul w w) w) w) w) w) w = (ring (2 * (7 * n + 6) + 1 + 1)).one) : (CharSumGen.Jp (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) ((chib n w))) = conj7 (CharSumGen.Jp (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) ((Sept2.chi7 n w))) := by
  unfold CharSumGen.Jp; rw [conj7_sum]
  exact sumK_ext (Cyclo7.cyc7 LibInt.intR) _ _ (fun t => by unfold chib; rw [conj7_mul, chi_iv n hpr w hw1 hw7, chi_iv n hpr w hw1 hw7]) _

theorem sum_one7 : ∀ k, sumK (Cyclo7.cyc7 LibInt.intR) (fun _ : Zp (2 * (7 * n + 6) + 1 + 1) => (Cyclo7.cyc7 LibInt.intR).one) (CMInert.allZ (2 * (7 * n + 6) + 1 + 1) k) = (Int.ofNat k, 0, 0, 0, 0, 0)
  | 0 => rfl
  | k + 1 => by
    show sumK (Cyclo7.cyc7 LibInt.intR) (fun _ : Zp (2 * (7 * n + 6) + 1 + 1) => (Cyclo7.cyc7 LibInt.intR).one) (CMInert.allZ (2 * (7 * n + 6) + 1 + 1) k ++ [mk (2 * (7 * n + 6) + 1 + 1) k]) = _
    rw [sumK_append, sum_one7 k]
    rfl

theorem scal_cancel (k : Nat) : ∀ u v : Int × Int × Int × Int × Int × Int, (Cyclo7.cyc7 LibInt.intR).mul u (Int.ofNat (k + 1), 0, 0, 0, 0, 0) = (Cyclo7.cyc7 LibInt.intR).mul v (Int.ofNat (k + 1), 0, 0, 0, 0, 0) → u = v
  | (m0, m1, m2, m3, m4, m5), (r0, r1, r2, r3, r4, r5), h => by
    have h0 : ((Cyclo7.cyc7 LibInt.intR).mul (m0, m1, m2, m3, m4, m5) (Int.ofNat (k + 1), 0, 0, 0, 0, 0)).1 = ((Cyclo7.cyc7 LibInt.intR).mul (r0, r1, r2, r3, r4, r5) (Int.ofNat (k + 1), 0, 0, 0, 0, 0)).1 := congrArg (fun s => s.1) h
    change (((m0 * Int.ofNat (k + 1)) + ((((m2 * 0) + (m3 * 0)) + (m4 * 0)) + (m5 * 0))) + (-(((((m1 * 0) + (m2 * 0)) + (m3 * 0)) + (m4 * 0)) + (m5 * 0)))) = (((r0 * Int.ofNat (k + 1)) + ((((r2 * 0) + (r3 * 0)) + (r4 * 0)) + (r5 * 0))) + (-(((((r1 * 0) + (r2 * 0)) + (r3 * 0)) + (r4 * 0)) + (r5 * 0)))) at h0
    have e0 : m0 = r0 := JacobiNorm.int_cancel _ _ k (by rw [show m0 * Int.ofNat (k + 1) = (((m0 * Int.ofNat (k + 1)) + ((((m2 * 0) + (m3 * 0)) + (m4 * 0)) + (m5 * 0))) + (-(((((m1 * 0) + (m2 * 0)) + (m3 * 0)) + (m4 * 0)) + (m5 * 0)))) by lib_int, h0]; lib_int)
    have h1 : ((Cyclo7.cyc7 LibInt.intR).mul (m0, m1, m2, m3, m4, m5) (Int.ofNat (k + 1), 0, 0, 0, 0, 0)).2.1 = ((Cyclo7.cyc7 LibInt.intR).mul (r0, r1, r2, r3, r4, r5) (Int.ofNat (k + 1), 0, 0, 0, 0, 0)).2.1 := congrArg (fun s => s.2.1) h
    change ((((m0 * 0) + (m1 * Int.ofNat (k + 1))) + (((m3 * 0) + (m4 * 0)) + (m5 * 0))) + (-(((((m1 * 0) + (m2 * 0)) + (m3 * 0)) + (m4 * 0)) + (m5 * 0)))) = ((((r0 * 0) + (r1 * Int.ofNat (k + 1))) + (((r3 * 0) + (r4 * 0)) + (r5 * 0))) + (-(((((r1 * 0) + (r2 * 0)) + (r3 * 0)) + (r4 * 0)) + (r5 * 0)))) at h1
    have e1 : m1 = r1 := JacobiNorm.int_cancel _ _ k (by rw [show m1 * Int.ofNat (k + 1) = ((((m0 * 0) + (m1 * Int.ofNat (k + 1))) + (((m3 * 0) + (m4 * 0)) + (m5 * 0))) + (-(((((m1 * 0) + (m2 * 0)) + (m3 * 0)) + (m4 * 0)) + (m5 * 0)))) by lib_int, h1]; lib_int)
    have h2 : ((Cyclo7.cyc7 LibInt.intR).mul (m0, m1, m2, m3, m4, m5) (Int.ofNat (k + 1), 0, 0, 0, 0, 0)).2.2.1 = ((Cyclo7.cyc7 LibInt.intR).mul (r0, r1, r2, r3, r4, r5) (Int.ofNat (k + 1), 0, 0, 0, 0, 0)).2.2.1 := congrArg (fun s => s.2.2.1) h
    change (((((m0 * 0) + (m1 * 0)) + (m2 * Int.ofNat (k + 1))) + ((m4 * 0) + (m5 * 0))) + (-(((((m1 * 0) + (m2 * 0)) + (m3 * 0)) + (m4 * 0)) + (m5 * 0)))) = (((((r0 * 0) + (r1 * 0)) + (r2 * Int.ofNat (k + 1))) + ((r4 * 0) + (r5 * 0))) + (-(((((r1 * 0) + (r2 * 0)) + (r3 * 0)) + (r4 * 0)) + (r5 * 0)))) at h2
    have e2 : m2 = r2 := JacobiNorm.int_cancel _ _ k (by rw [show m2 * Int.ofNat (k + 1) = (((((m0 * 0) + (m1 * 0)) + (m2 * Int.ofNat (k + 1))) + ((m4 * 0) + (m5 * 0))) + (-(((((m1 * 0) + (m2 * 0)) + (m3 * 0)) + (m4 * 0)) + (m5 * 0)))) by lib_int, h2]; lib_int)
    have h3 : ((Cyclo7.cyc7 LibInt.intR).mul (m0, m1, m2, m3, m4, m5) (Int.ofNat (k + 1), 0, 0, 0, 0, 0)).2.2.2.1 = ((Cyclo7.cyc7 LibInt.intR).mul (r0, r1, r2, r3, r4, r5) (Int.ofNat (k + 1), 0, 0, 0, 0, 0)).2.2.2.1 := congrArg (fun s => s.2.2.2.1) h
    change ((((((m0 * 0) + (m1 * 0)) + (m2 * 0)) + (m3 * Int.ofNat (k + 1))) + (m5 * 0)) + (-(((((m1 * 0) + (m2 * 0)) + (m3 * 0)) + (m4 * 0)) + (m5 * 0)))) = ((((((r0 * 0) + (r1 * 0)) + (r2 * 0)) + (r3 * Int.ofNat (k + 1))) + (r5 * 0)) + (-(((((r1 * 0) + (r2 * 0)) + (r3 * 0)) + (r4 * 0)) + (r5 * 0)))) at h3
    have e3 : m3 = r3 := JacobiNorm.int_cancel _ _ k (by rw [show m3 * Int.ofNat (k + 1) = ((((((m0 * 0) + (m1 * 0)) + (m2 * 0)) + (m3 * Int.ofNat (k + 1))) + (m5 * 0)) + (-(((((m1 * 0) + (m2 * 0)) + (m3 * 0)) + (m4 * 0)) + (m5 * 0)))) by lib_int, h3]; lib_int)
    have h4 : ((Cyclo7.cyc7 LibInt.intR).mul (m0, m1, m2, m3, m4, m5) (Int.ofNat (k + 1), 0, 0, 0, 0, 0)).2.2.2.2.1 = ((Cyclo7.cyc7 LibInt.intR).mul (r0, r1, r2, r3, r4, r5) (Int.ofNat (k + 1), 0, 0, 0, 0, 0)).2.2.2.2.1 := congrArg (fun s => s.2.2.2.2.1) h
    change ((((((m0 * 0) + (m1 * 0)) + (m2 * 0)) + (m3 * 0)) + (m4 * Int.ofNat (k + 1))) + (-(((((m1 * 0) + (m2 * 0)) + (m3 * 0)) + (m4 * 0)) + (m5 * 0)))) = ((((((r0 * 0) + (r1 * 0)) + (r2 * 0)) + (r3 * 0)) + (r4 * Int.ofNat (k + 1))) + (-(((((r1 * 0) + (r2 * 0)) + (r3 * 0)) + (r4 * 0)) + (r5 * 0)))) at h4
    have e4 : m4 = r4 := JacobiNorm.int_cancel _ _ k (by rw [show m4 * Int.ofNat (k + 1) = ((((((m0 * 0) + (m1 * 0)) + (m2 * 0)) + (m3 * 0)) + (m4 * Int.ofNat (k + 1))) + (-(((((m1 * 0) + (m2 * 0)) + (m3 * 0)) + (m4 * 0)) + (m5 * 0)))) by lib_int, h4]; lib_int)
    have h5 : ((Cyclo7.cyc7 LibInt.intR).mul (m0, m1, m2, m3, m4, m5) (Int.ofNat (k + 1), 0, 0, 0, 0, 0)).2.2.2.2.2 = ((Cyclo7.cyc7 LibInt.intR).mul (r0, r1, r2, r3, r4, r5) (Int.ofNat (k + 1), 0, 0, 0, 0, 0)).2.2.2.2.2 := congrArg (fun s => s.2.2.2.2.2) h
    change (((((((m0 * 0) + (m1 * 0)) + (m2 * 0)) + (m3 * 0)) + (m4 * 0)) + (m5 * Int.ofNat (k + 1))) + (-(((((m1 * 0) + (m2 * 0)) + (m3 * 0)) + (m4 * 0)) + (m5 * 0)))) = (((((((r0 * 0) + (r1 * 0)) + (r2 * 0)) + (r3 * 0)) + (r4 * 0)) + (r5 * Int.ofNat (k + 1))) + (-(((((r1 * 0) + (r2 * 0)) + (r3 * 0)) + (r4 * 0)) + (r5 * 0)))) at h5
    have e5 : m5 = r5 := JacobiNorm.int_cancel _ _ k (by rw [show m5 * Int.ofNat (k + 1) = (((((((m0 * 0) + (m1 * 0)) + (m2 * 0)) + (m3 * 0)) + (m4 * 0)) + (m5 * Int.ofNat (k + 1))) + (-(((((m1 * 0) + (m2 * 0)) + (m3 * 0)) + (m4 * 0)) + (m5 * 0)))) by lib_int, h5]; lib_int)
    rw [e0, e1, e2, e3, e4, e5]

/-- **N(J) = p**: the septic Jacobi sum J = J(χ, χ) ∈ ℤ[ζ₇] satisfies J · conj(J) = p. -/
theorem sept_norm (hpr : ∀ d, Dv d (2 * (7 * n + 6) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (7 * n + 6) + 1 + 1 + 1) (w : Zp (2 * (7 * n + 6) + 1 + 1)) (hw1 : w ≠ (ring (2 * (7 * n + 6) + 1 + 1)).one) (hw7 : (ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul w w) w) w) w) w) w = (ring (2 * (7 * n + 6) + 1 + 1)).one) : (Cyclo7.cyc7 LibInt.intR).mul (CharSumGen.Jp (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) ((Sept2.chi7 n w))) (conj7 (CharSumGen.Jp (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) ((Sept2.chi7 n w)))) = (Int.ofNat (2 * (7 * n + 6) + 1 + 1 + 1), 0, 0, 0, 0, 0) := by
  have h2 := E2gen n hpr _ (Sept2.chi7_mul n hpr w hw1 hw7) (rho n w) (fun c => rfl) (rho_zero n w) (rho_sum n hpr w hw1 hw7)
  have h3 := E2gen n hpr _ (chib_mul n hpr w hw1 hw7) (rhob n w) (fun c => rfl) (rhob_zero n w) (rhob_sum n hpr w hw1 hw7)
  have h1 := E1 n hpr w hw1 hw7
  have h4 := E4 n hpr w hw1 hw7
  have hcm : (Cyclo7.cyc7 LibInt.intR).mul (chib n w ((ring (2 * (7 * n + 6) + 1 + 1)).neg (ring (2 * (7 * n + 6) + 1 + 1)).one)) (chib n w ((ring (2 * (7 * n + 6) + 1 + 1)).neg (ring (2 * (7 * n + 6) + 1 + 1)).one)) = (Cyclo7.cyc7 LibInt.intR).one := by rw [chib_neg1 n hpr w hw1 hw7]; lib_ring
  let G := (gring (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1))
  have key : gmul (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (mono (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (ring (2 * (7 * n + 6) + 1 + 1)).zero ((Cyclo7.cyc7 LibInt.intR).mul (CharSumGen.Jp (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) ((Sept2.chi7 n w))) (CharSumGen.Jp (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) ((chib n w))))) (CharSumGen.Xv (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6))) = gmul (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (mono (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (ring (2 * (7 * n + 6) + 1 + 1)).zero ((CharSumGen.Pp (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6))))) (CharSumGen.Xv (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6))) := by
    have L : G.mul (G.mul (CharSumGen.Gv (2 * (7 * n + 6)) ((Sept2.chi7 n w))) (CharSumGen.Gv (2 * (7 * n + 6)) ((Sept2.chi7 n w)))) (G.mul (CharSumGen.Gv (2 * (7 * n + 6)) ((chib n w))) (CharSumGen.Gv (2 * (7 * n + 6)) ((chib n w))))
        = G.mul (G.mul (CharSumGen.Gv (2 * (7 * n + 6)) ((Sept2.chi7 n w))) (CharSumGen.Gv (2 * (7 * n + 6)) ((chib n w)))) (G.mul (CharSumGen.Gv (2 * (7 * n + 6)) ((Sept2.chi7 n w))) (CharSumGen.Gv (2 * (7 * n + 6)) ((chib n w)))) := by lib_ring
    have h2' : G.mul (CharSumGen.Gv (2 * (7 * n + 6)) ((Sept2.chi7 n w))) (CharSumGen.Gv (2 * (7 * n + 6)) ((Sept2.chi7 n w))) = G.mul (mono (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (ring (2 * (7 * n + 6) + 1 + 1)).zero ((CharSumGen.Jp (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) ((Sept2.chi7 n w))))) (CharSumGen.Gv (2 * (7 * n + 6)) ((rho n w))) := h2
    have h3' : G.mul (CharSumGen.Gv (2 * (7 * n + 6)) ((chib n w))) (CharSumGen.Gv (2 * (7 * n + 6)) ((chib n w))) = G.mul (mono (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (ring (2 * (7 * n + 6) + 1 + 1)).zero ((CharSumGen.Jp (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) ((chib n w))))) (CharSumGen.Gv (2 * (7 * n + 6)) ((rhob n w))) := h3
    have h1' : G.mul (CharSumGen.Gv (2 * (7 * n + 6)) ((Sept2.chi7 n w))) (CharSumGen.Gv (2 * (7 * n + 6)) ((chib n w))) = G.mul (mono (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (ring (2 * (7 * n + 6) + 1 + 1)).zero (chib n w ((ring (2 * (7 * n + 6) + 1 + 1)).neg (ring (2 * (7 * n + 6) + 1 + 1)).one))) (CharSumGen.Xv (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6))) := h1
    have h4' : G.mul (CharSumGen.Gv (2 * (7 * n + 6)) ((rho n w))) (CharSumGen.Gv (2 * (7 * n + 6)) ((rhob n w))) = G.mul (mono (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (ring (2 * (7 * n + 6) + 1 + 1)).zero ((Cyclo7.cyc7 LibInt.intR).one)) (CharSumGen.Xv (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6))) := h4
    have hX' : G.mul (CharSumGen.Xv (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6))) (CharSumGen.Xv (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6))) = G.mul (mono (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (ring (2 * (7 * n + 6) + 1 + 1)).zero ((CharSumGen.Pp (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6))))) (CharSumGen.Xv (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6))) := CharSumGen.XX (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6))
    have m2 : ∀ s t, G.mul (mono (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (ring (2 * (7 * n + 6) + 1 + 1)).zero s) (mono (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (ring (2 * (7 * n + 6) + 1 + 1)).zero t) = mono (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (ring (2 * (7 * n + 6) + 1 + 1)).zero ((Cyclo7.cyc7 LibInt.intR).mul s t) := fun s t => by
      show gmul (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) _ _ = _; rw [mono_mul, show (ring (2 * (7 * n + 6) + 1 + 1)).add (ring (2 * (7 * n + 6) + 1 + 1)).zero (ring (2 * (7 * n + 6) + 1 + 1)).zero = (ring (2 * (7 * n + 6) + 1 + 1)).zero by lib_ring]
    rw [h2', h3', h1'] at L
    rw [show G.mul (G.mul (mono (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (ring (2 * (7 * n + 6) + 1 + 1)).zero ((CharSumGen.Jp (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) ((Sept2.chi7 n w))))) (CharSumGen.Gv (2 * (7 * n + 6)) ((rho n w)))) (G.mul (mono (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (ring (2 * (7 * n + 6) + 1 + 1)).zero ((CharSumGen.Jp (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) ((chib n w))))) (CharSumGen.Gv (2 * (7 * n + 6)) ((rhob n w))))
        = G.mul (G.mul (mono (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (ring (2 * (7 * n + 6) + 1 + 1)).zero ((CharSumGen.Jp (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) ((Sept2.chi7 n w))))) (mono (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (ring (2 * (7 * n + 6) + 1 + 1)).zero ((CharSumGen.Jp (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) ((chib n w)))))) (G.mul (CharSumGen.Gv (2 * (7 * n + 6)) ((rho n w))) (CharSumGen.Gv (2 * (7 * n + 6)) ((rhob n w)))) by lib_ring,
      h4', m2, show G.mul (G.mul (mono (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (ring (2 * (7 * n + 6) + 1 + 1)).zero (chib n w ((ring (2 * (7 * n + 6) + 1 + 1)).neg (ring (2 * (7 * n + 6) + 1 + 1)).one))) (CharSumGen.Xv (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)))) (G.mul (mono (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (ring (2 * (7 * n + 6) + 1 + 1)).zero (chib n w ((ring (2 * (7 * n + 6) + 1 + 1)).neg (ring (2 * (7 * n + 6) + 1 + 1)).one))) (CharSumGen.Xv (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6))))
        = G.mul (G.mul (mono (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (ring (2 * (7 * n + 6) + 1 + 1)).zero (chib n w ((ring (2 * (7 * n + 6) + 1 + 1)).neg (ring (2 * (7 * n + 6) + 1 + 1)).one))) (mono (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (ring (2 * (7 * n + 6) + 1 + 1)).zero (chib n w ((ring (2 * (7 * n + 6) + 1 + 1)).neg (ring (2 * (7 * n + 6) + 1 + 1)).one)))) (G.mul (CharSumGen.Xv (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6))) (CharSumGen.Xv (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)))) by lib_ring,
      hX', m2, hcm, show G.mul (mono (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (ring (2 * (7 * n + 6) + 1 + 1)).zero ((Cyclo7.cyc7 LibInt.intR).mul (CharSumGen.Jp (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) ((Sept2.chi7 n w))) (CharSumGen.Jp (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) ((chib n w))))) (G.mul (mono (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (ring (2 * (7 * n + 6) + 1 + 1)).zero ((Cyclo7.cyc7 LibInt.intR).one)) (CharSumGen.Xv (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6))))
        = G.mul (G.mul (mono (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (ring (2 * (7 * n + 6) + 1 + 1)).zero ((Cyclo7.cyc7 LibInt.intR).mul (CharSumGen.Jp (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) ((Sept2.chi7 n w))) (CharSumGen.Jp (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) ((chib n w))))) (mono (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (ring (2 * (7 * n + 6) + 1 + 1)).zero ((Cyclo7.cyc7 LibInt.intR).one))) (CharSumGen.Xv (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6))) by lib_ring,
      m2, show G.mul (mono (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (ring (2 * (7 * n + 6) + 1 + 1)).zero ((Cyclo7.cyc7 LibInt.intR).one)) (G.mul (mono (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (ring (2 * (7 * n + 6) + 1 + 1)).zero ((CharSumGen.Pp (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6))))) (CharSumGen.Xv (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)))) = G.mul (G.mul (mono (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (ring (2 * (7 * n + 6) + 1 + 1)).zero ((Cyclo7.cyc7 LibInt.intR).one)) (mono (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (ring (2 * (7 * n + 6) + 1 + 1)).zero ((CharSumGen.Pp (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)))))) (CharSumGen.Xv (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6))) by lib_ring,
      m2, (Cyclo7.cyc7 LibInt.intR).mul_comm _ (Cyclo7.cyc7 LibInt.intR).one, (Cyclo7.cyc7 LibInt.intR).one_mul, (Cyclo7.cyc7 LibInt.intR).one_mul] at L
    exact L
  have k0 := congrArg (fun u => gt (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) u (ring (2 * (7 * n + 6) + 1 + 1)).zero) key
  have k1 : (Cyclo7.cyc7 LibInt.intR).mul ((Cyclo7.cyc7 LibInt.intR).mul (CharSumGen.Jp (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) ((Sept2.chi7 n w))) (CharSumGen.Jp (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) ((chib n w)))) (gt (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (CharSumGen.Xv (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6))) (ring (2 * (7 * n + 6) + 1 + 1)).zero) = (Cyclo7.cyc7 LibInt.intR).mul (CharSumGen.Pp (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6))) (gt (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (CharSumGen.Xv (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6))) (ring (2 * (7 * n + 6) + 1 + 1)).zero) := by
    have := k0
    rw [JacobiNorm.mono0_mulg, JacobiNorm.mono0_mulg] at this
    exact this
  have hP : (CharSumGen.Pp (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6))) = (Int.ofNat (2 * (7 * n + 6) + 1 + 1 + 1), 0, 0, 0, 0, 0) := sum_one7 n _
  have hX0 : gt (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6) + 1 + 1) (CharSumGen.Xv (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6))) (ring (2 * (7 * n + 6) + 1 + 1)).zero = (Int.ofNat (2 * (7 * n + 6) + 1 + 1), 0, 0, 0, 0, 0) := by
    rw [CharSumGen.gt_X]; unfold delta; rw [ite_pos' _ _ rfl, (Cyclo7.cyc7 LibInt.intR).mul_comm, (Cyclo7.cyc7 LibInt.intR).one_mul, hP]
    apply Prod.ext
    · show Int.ofNat (2 * (7 * n + 6) + 1 + 1) + 1 + -1 = Int.ofNat (2 * (7 * n + 6) + 1 + 1); lib_int
    apply Prod.ext
    · show (0 : Int) + -0 = 0; rfl
    apply Prod.ext
    · show (0 : Int) + -0 = 0; rfl
    apply Prod.ext
    · show (0 : Int) + -0 = 0; rfl
    apply Prod.ext
    · show (0 : Int) + -0 = 0; rfl
    · show (0 : Int) + -0 = 0; rfl
  rw [hX0, hP, Jb_conj n hpr w hw1 hw7] at k1
  exact scal_cancel (2 * (7 * n + 6) + 1) _ _ k1

end Sept3

#print axioms Sept3.chi_one
#print axioms Sept3.neg1_ne
#print axioms Sept3.chi_iv
#print axioms Sept3.rho_mul
#print axioms Sept3.chib_mul
#print axioms Sept3.rhob_mul
#print axioms Sept3.kill
#print axioms Sept3.rho_sum
#print axioms Sept3.chib_sum
#print axioms Sept3.rhob_sum
#print axioms Sept3.chib_one
#print axioms Sept3.chib_zero
#print axioms Sept3.rho_one
#print axioms Sept3.rho_zero
#print axioms Sept3.rhob_one
#print axioms Sept3.rhob_zero
#print axioms Sept3.chib_neg1
#print axioms Sept3.rhob_neg1
#print axioms Sept3.gt_sq
#print axioms Sept3.conv_X
#print axioms Sept3.E2gen
#print axioms Sept3.E1
#print axioms Sept3.E4
#print axioms Sept3.conj7_mul
#print axioms Sept3.conj7_add
#print axioms Sept3.conj7_sum
#print axioms Sept3.Jb_conj
#print axioms Sept3.sum_one7
#print axioms Sept3.scal_cancel
#print axioms Sept3.sept_norm
