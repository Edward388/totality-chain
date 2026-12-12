/-
  lang/QuartJacobi — G2 (T43): the quartic Jacobi sum J = Σ χ(t)χ(1 − t) ∈ ℤ[i] has norm p.

  p = 4n + 5, χ = QuartChar.chi4, χ̄(x) = χ(x⁻¹) = conj χ(x), ρ = χ² (the quadratic character). In ℤ[i][C_p] (CharSumGen):
    g ⋆ ḡ = χ(−1) X,  g ⋆ g = J g_ρ,  ḡ ⋆ ḡ = J̄ g_ρ,  g_ρ ⋆ g_ρ = X,  X ⋆ X = p X
  so J J̄ X = (g ḡ)² = p X and, at ζ⁰, J = a + bi has a² + b² = p:
      quart_norm
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.QuartChar
import lang.CharSumGen
import lang.JacobiNorm

namespace QuartJacobi

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius QuartChar GroupRing GroupRingFrob

variable (n : Nat)

def ivq (x : Zp (4 * n + 3 + 1)) : Zp (4 * n + 3 + 1) := pw (ring (4 * n + 3 + 1)) x (4 * n + 3)
def Jq (ψ : Zp (4 * n + 3 + 1) → Int × Int) : Int × Int := sumK (Cyclo4.cyc4 LibInt.intR) (fun t => (Cyclo4.cyc4 LibInt.intR).mul (ψ t) (ψ ((ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one ((ring (4 * n + 3 + 1)).neg t)))) (LL n)
def Ppq : Int × Int := sumK (Cyclo4.cyc4 LibInt.intR) (fun _ : Zp (4 * n + 3 + 1) => (Cyclo4.cyc4 LibInt.intR).one) (LL n)
def gconj (z : Int × Int) : Int × Int := (z.1, -z.2)

theorem ivq_mul (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (x : Zp (4 * n + 3 + 1)) (hx : x ≠ (ring (4 * n + 3 + 1)).zero) : (ring (4 * n + 3 + 1)).mul (ivq n x) x = (ring (4 * n + 3 + 1)).one := inv_exists (4 * n + 3) hpr x hx
theorem ivq_iv (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (x : Zp (4 * n + 3 + 1)) : ivq n (ivq n x) = x := CharSumGen.iv_iv (4 * n + 2) hpr x
theorem ivq_zero : ivq n (ring (4 * n + 3 + 1)).zero = (ring (4 * n + 3 + 1)).zero := HasseCM.pw_zero_succ (ring (4 * n + 3 + 1)) (4 * n + 2)
theorem ivq_one : ivq n (ring (4 * n + 3 + 1)).one = (ring (4 * n + 3 + 1)).one := CubicChar.pw_one'' (ring (4 * n + 3 + 1)) _
theorem ivq_mulmul (x y : Zp (4 * n + 3 + 1)) : ivq n ((ring (4 * n + 3 + 1)).mul x y) = (ring (4 * n + 3 + 1)).mul (ivq n x) (ivq n y) := pw_mul (ring (4 * n + 3 + 1)) x y _

theorem S_ne' (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ψ : Zp (4 * n + 3 + 1) → Int × Int) (hm : ∀ x y, ψ ((ring (4 * n + 3 + 1)).mul x y) = (Cyclo4.cyc4 LibInt.intR).mul (ψ x) (ψ y)) (c : Zp (4 * n + 3 + 1)) (hc : c ≠ (ring (4 * n + 3 + 1)).zero) :
    sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (ψ a) (ψ ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg a)))) (LL n) = (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (ψ c) (ψ c)) (Jq n ψ) :=
  CharSumGen.S_ne (Cyclo4.cyc4 LibInt.intR) (4 * n + 2) hpr ψ hm c hc
theorem S_zero' (ψ : Zp (4 * n + 3 + 1) → Int × Int) (hm : ∀ x y, ψ ((ring (4 * n + 3 + 1)).mul x y) = (Cyclo4.cyc4 LibInt.intR).mul (ψ x) (ψ y)) : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (ψ a) (ψ ((ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).zero ((ring (4 * n + 3 + 1)).neg a)))) (LL n) = (Cyclo4.cyc4 LibInt.intR).mul (ψ ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) (sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (ψ a) (ψ a)) (LL n)) :=
  CharSumGen.S_zero (Cyclo4.cyc4 LibInt.intR) (4 * n + 2) ψ hm
theorem D_ne' (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ψ : Zp (4 * n + 3 + 1) → Int × Int) (hm : ∀ x y, ψ ((ring (4 * n + 3 + 1)).mul x y) = (Cyclo4.cyc4 LibInt.intR).mul (ψ x) (ψ y)) (h1 : ψ (ring (4 * n + 3 + 1)).one = (Cyclo4.cyc4 LibInt.intR).one) (h0 : ψ (ring (4 * n + 3 + 1)).zero = (Cyclo4.cyc4 LibInt.intR).zero) (hs : sumK (Cyclo4.cyc4 LibInt.intR) ψ (LL n) = (Cyclo4.cyc4 LibInt.intR).zero) (c : Zp (4 * n + 3 + 1)) (hc : c ≠ (ring (4 * n + 3 + 1)).zero) :
    sumK (Cyclo4.cyc4 LibInt.intR) (fun b => (Cyclo4.cyc4 LibInt.intR).mul (ψ ((ring (4 * n + 3 + 1)).add c b)) (ψ (ivq n b))) (LL n) = (Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one :=
  CharSumGen.D_ne (Cyclo4.cyc4 LibInt.intR) (4 * n + 2) hpr ψ hm h1 h0 hs c hc
theorem D_zero' (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ψ : Zp (4 * n + 3 + 1) → Int × Int) (hm : ∀ x y, ψ ((ring (4 * n + 3 + 1)).mul x y) = (Cyclo4.cyc4 LibInt.intR).mul (ψ x) (ψ y)) (h1 : ψ (ring (4 * n + 3 + 1)).one = (Cyclo4.cyc4 LibInt.intR).one) (h0 : ψ (ring (4 * n + 3 + 1)).zero = (Cyclo4.cyc4 LibInt.intR).zero) :
    sumK (Cyclo4.cyc4 LibInt.intR) (fun b => (Cyclo4.cyc4 LibInt.intR).mul (ψ b) (ψ (ivq n b))) (LL n) = (Cyclo4.cyc4 LibInt.intR).add (Ppq n) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one) :=
  CharSumGen.D_zero (Cyclo4.cyc4 LibInt.intR) (4 * n + 2) hpr ψ hm h1 h0

theorem chi_one (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) : chi4 n ι (ring (4 * n + 3 + 1)).one = (Cyclo4.cyc4 LibInt.intR).one := val4 n hpr ι hi (ring (4 * n + 3 + 1)).one (PowerSum.one_ne_zero' _) 0 (Nat.zero_lt_succ 3) (CubicChar.pw_one'' (ring (4 * n + 3 + 1)) _)

/-- χ(x⁻¹) = conj χ(x). -/
theorem chi_ivq (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (x : Zp (4 * n + 3 + 1)) : chi4 n ι (ivq n x) = gconj (chi4 n ι x) := by
  by_cases hx : x = (ring (4 * n + 3 + 1)).zero
  · rw [hx, ivq_zero, chi4_zero]; rfl
  have h1 : (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι (ivq n x)) (chi4 n ι x) = (Cyclo4.cyc4 LibInt.intR).one := by rw [← chi4_mul n hpr ι hi, ivq_mul n hpr x hx, chi_one n hpr ι hi]
  have h2 : (Cyclo4.cyc4 LibInt.intR).mul (gconj (chi4 n ι x)) (chi4 n ι x) = (Cyclo4.cyc4 LibInt.intR).one := by
    match exists_j n hpr ι hi x hx with
    | ⟨j, hj, ej⟩ =>
      rw [val4 n hpr ι hi x hx j hj ej]
      match j, hj with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
      | k + 4, hk => exact absurd hk (fun h => Nat.lt_irrefl 4 (Nat.lt_of_le_of_lt (Nat.le_add_left 4 k) h))
  calc chi4 n ι (ivq n x) = (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι (ivq n x)) ((Cyclo4.cyc4 LibInt.intR).mul (gconj (chi4 n ι x)) (chi4 n ι x)) := by rw [h2]; lib_ring
    _ = (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι (ivq n x)) (chi4 n ι x)) (gconj (chi4 n ι x)) := by lib_ring
    _ = gconj (chi4 n ι x) := by rw [h1]; lib_ring

def rho (ι x : Zp (4 * n + 3 + 1)) : Int × Int := (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι x) (chi4 n ι x)
def chib (ι x : Zp (4 * n + 3 + 1)) : Int × Int := chi4 n ι (ivq n x)

theorem rho_mul (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (x y : Zp (4 * n + 3 + 1)) : rho n ι ((ring (4 * n + 3 + 1)).mul x y) = (Cyclo4.cyc4 LibInt.intR).mul (rho n ι x) (rho n ι y) := by
  unfold rho; rw [chi4_mul n hpr ι hi]; lib_ring
theorem chib_mul (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (x y : Zp (4 * n + 3 + 1)) : chib n ι ((ring (4 * n + 3 + 1)).mul x y) = (Cyclo4.cyc4 LibInt.intR).mul (chib n ι x) (chib n ι y) := by
  unfold chib; rw [ivq_mulmul, chi4_mul n hpr ι hi]

/-- ρ(x) is real: ρ(x⁻¹) = ρ(x). -/
theorem rho_iv (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (x : Zp (4 * n + 3 + 1)) : rho n ι (ivq n x) = rho n ι x := by
  unfold rho; rw [chi_ivq n hpr ι hi]
  by_cases hx : x = (ring (4 * n + 3 + 1)).zero
  · rw [hx, chi4_zero]; rfl
  match exists_j n hpr ι hi x hx with
  | ⟨j, hj, ej⟩ =>
    rw [val4 n hpr ι hi x hx j hj ej]
    match j, hj with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | k + 4, hk => exact absurd hk (fun h => Nat.lt_irrefl 4 (Nat.lt_of_le_of_lt (Nat.le_add_left 4 k) h))

theorem rho_sum (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) : sumK (Cyclo4.cyc4 LibInt.intR) (rho n ι) (LL n) = (Cyclo4.cyc4 LibInt.intR).zero := by
  match PowerSum.exists_nonroot (4 * n + 3) hpr (2 * n + 1) (by rw [show 4 * n + 3 = (2 * n + 1 + 1) + (2 * n + 1) by lib_nat]; exact Nat.le_add_right _ _) with
  | ⟨x0, hx0, hn⟩ =>
    have hre := CharSumGen.sum_scale (Cyclo4.cyc4 LibInt.intR) (4 * n + 2) hpr (rho n ι) x0 hx0
    have e : sumK (Cyclo4.cyc4 LibInt.intR) (fun x => rho n ι ((ring (4 * n + 3 + 1)).mul x0 x)) (LL n) = (Cyclo4.cyc4 LibInt.intR).mul (rho n ι x0) (sumK (Cyclo4.cyc4 LibInt.intR) (rho n ι) (LL n)) := by
      rw [mul_sumK]; exact sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun x => rho_mul n hpr ι hi x0 x) _
    have hre' : (Cyclo4.cyc4 LibInt.intR).mul (rho n ι x0) (sumK (Cyclo4.cyc4 LibInt.intR) (rho n ι) (LL n)) = sumK (Cyclo4.cyc4 LibInt.intR) (rho n ι) (LL n) := e.symm.trans hre
    match exists_j n hpr ι hi x0 hx0 with
    | ⟨j, hj, ej⟩ =>
      have hr : rho n ι x0 = (-1, 0) := by
        unfold rho; rw [val4 n hpr ι hi x0 hx0 j hj ej]
        match j, hj with
        | 0, _ => exact absurd (by rw [show 2 * n + 1 + 1 = (n + 1) * 2 by lib_nat, ← TwoPower.pwpow, ej]; rfl) hn
        | 1, _ => rfl
        | 2, _ =>
          exfalso; apply hn
          rw [show 2 * n + 1 + 1 = (n + 1) * 2 by lib_nat, ← TwoPower.pwpow, ej, p2, p2, hi]; lib_ring
        | 3, _ => rfl
        | k + 4, hk => exact absurd hk (fun h => Nat.lt_irrefl 4 (Nat.lt_of_le_of_lt (Nat.le_add_left 4 k) h))
      rw [hr] at hre'
      generalize sumK (Cyclo4.cyc4 LibInt.intR) (rho n ι) (LL n) = S at hre' ⊢
      match S with
      | (a, b) =>
        have h1 : (Cyclo4.c4mul LibInt.intR (-1, 0) (a, b)).1 = a := congrArg Prod.fst hre'
        have h2 : (Cyclo4.c4mul LibInt.intR (-1, 0) (a, b)).2 = b := congrArg Prod.snd hre'
        change -1 * a + -(0 * b) = a at h1
        change -1 * b + 0 * a = b at h2
        have ha : a = 0 := int2 a (by rw [show a + a = a - (-1 * a + -(0 * b)) by lib_int, h1]; lib_int)
        have hb : b = 0 := int2 b (by rw [show b + b = b - (-1 * b + 0 * a) by lib_int, h2]; lib_int)
        rw [ha, hb]; rfl

def Gq (ψ : Zp (4 * n + 3 + 1) → Int × Int) : V (Int × Int) ((4 * n + 3 + 1) + 1) := tb (4 * n + 3 + 1) ψ
def Nq : V (Int × Int) ((4 * n + 3 + 1) + 1) := tb (4 * n + 3 + 1) (fun _ => (Cyclo4.cyc4 LibInt.intR).one)
def Xq : V (Int × Int) ((4 * n + 3 + 1) + 1) := gadd (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (mono (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (Ppq n)) (gneg (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (Nq n))

theorem gt_Xq (c : Zp (4 * n + 3 + 1)) : gt (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (Xq n) c = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (Ppq n) (delta (Cyclo4.cyc4 LibInt.intR) c (ring (4 * n + 3 + 1)).zero)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one) := CharSumGen.gt_X (Cyclo4.cyc4 LibInt.intR) (4 * n + 2) c
theorem XXq : gmul (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (Xq n) (Xq n) = gmul (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (mono (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (Ppq n)) (Xq n) := CharSumGen.XX (Cyclo4.cyc4 LibInt.intR) (4 * n + 2)
theorem convq (ψ ψ' : Zp (4 * n + 3 + 1) → Int × Int) (hm' : ∀ x y, ψ' ((ring (4 * n + 3 + 1)).mul x y) = (Cyclo4.cyc4 LibInt.intR).mul (ψ' x) (ψ' y)) (c : Zp (4 * n + 3 + 1)) :
    gt (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (gmul (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (Gq n ψ) (Gq n ψ')) c = (Cyclo4.cyc4 LibInt.intR).mul (ψ' ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) (sumK (Cyclo4.cyc4 LibInt.intR) (fun b => (Cyclo4.cyc4 LibInt.intR).mul (ψ ((ring (4 * n + 3 + 1)).add c b)) (ψ' b)) (LL n)) :=
  CharSumGen.conv_D (Cyclo4.cyc4 LibInt.intR) (4 * n + 2) ψ ψ' hm' c

theorem gt_sq (ψ : Zp (4 * n + 3 + 1) → Int × Int) (c : Zp (4 * n + 3 + 1)) :
    gt (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (gmul (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (Gq n ψ) (Gq n ψ)) c = sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (ψ a) (ψ ((ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg a)))) (LL n) := by
  rw [gt_mul]; exact sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun a => by unfold Gq; rw [gt_tb, gt_tb]) _

theorem chib_sum (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) : sumK (Cyclo4.cyc4 LibInt.intR) (chib n ι) (LL n) = (Cyclo4.cyc4 LibInt.intR).zero := by
  have hre := reindex (Cyclo4.cyc4 LibInt.intR) _ (CMInert.complete_allZ (4 * n + 3 + 1) (Cyclo4.cyc4 LibInt.intR)) (ivq n) (ivq n) (ivq_iv n hpr) (ivq_iv n hpr) (chi4 n ι)
  exact hre.trans (chi4_sum n hpr ι hi)

/-- the X-shape of ψ ⋆ ψ' when ψ'(b) = ψ(b⁻¹). -/
theorem conv_X (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ψ ψ' : Zp (4 * n + 3 + 1) → Int × Int) (hm : ∀ x y, ψ ((ring (4 * n + 3 + 1)).mul x y) = (Cyclo4.cyc4 LibInt.intR).mul (ψ x) (ψ y)) (hm' : ∀ x y, ψ' ((ring (4 * n + 3 + 1)).mul x y) = (Cyclo4.cyc4 LibInt.intR).mul (ψ' x) (ψ' y))
    (h1 : ψ (ring (4 * n + 3 + 1)).one = (Cyclo4.cyc4 LibInt.intR).one) (h0 : ψ (ring (4 * n + 3 + 1)).zero = (Cyclo4.cyc4 LibInt.intR).zero) (hs : sumK (Cyclo4.cyc4 LibInt.intR) ψ (LL n) = (Cyclo4.cyc4 LibInt.intR).zero) (hiv : ∀ b, ψ' b = ψ (ivq n b)) :
    gmul (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (Gq n ψ) (Gq n ψ') = gmul (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (mono (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (ψ' ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one))) (Xq n) :=
  ext (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) _ _ (fun c => by
    rw [convq n ψ ψ' hm' c, JacobiNorm.mono0_mulg, gt_Xq]
    rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun b => by rw [hiv b])]
    by_cases hc : c = (ring (4 * n + 3 + 1)).zero
    · rw [hc]
      rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun b => by rw [(ring (4 * n + 3 + 1)).zero_add]), D_zero' n hpr ψ hm h1 h0]
      unfold delta; rw [ite_pos' _ _ rfl]; lib_ring
    · rw [D_ne' n hpr ψ hm h1 h0 hs c hc]
      unfold delta; rw [ite_neg' _ _ hc]; lib_ring)

theorem chib_one (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) : chib n ι (ring (4 * n + 3 + 1)).one = (Cyclo4.cyc4 LibInt.intR).one := by unfold chib; rw [ivq_one, chi_one n hpr ι hi]
theorem chib_zero (ι : Zp (4 * n + 3 + 1)) : chib n ι (ring (4 * n + 3 + 1)).zero = (Cyclo4.cyc4 LibInt.intR).zero := by unfold chib; rw [ivq_zero, chi4_zero]; rfl
theorem rho_one (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) : rho n ι (ring (4 * n + 3 + 1)).one = (Cyclo4.cyc4 LibInt.intR).one := by unfold rho; rw [chi_one n hpr ι hi]; lib_ring
theorem rho_zero (ι : Zp (4 * n + 3 + 1)) : rho n ι (ring (4 * n + 3 + 1)).zero = (Cyclo4.cyc4 LibInt.intR).zero := by unfold rho; rw [chi4_zero]; rfl
theorem rho_neg1 (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) : rho n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) = (Cyclo4.cyc4 LibInt.intR).one := by
  unfold rho; rw [← chi4_mul n hpr ι hi, show (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) = (ring (4 * n + 3 + 1)).one by lib_ring, chi_one n hpr ι hi]

theorem E1 (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) : gmul (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (Gq n (chi4 n ι)) (Gq n (chib n ι)) = gmul (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (mono (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (chib n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one))) (Xq n) :=
  conv_X n hpr _ _ (chi4_mul n hpr ι hi) (chib_mul n hpr ι hi) (chi_one n hpr ι hi) (chi4_zero n ι) (chi4_sum n hpr ι hi) (fun _ => rfl)

theorem E4 (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) : gmul (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (Gq n (rho n ι)) (Gq n (rho n ι)) = gmul (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (mono (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (Cyclo4.cyc4 LibInt.intR).one) (Xq n) := by
  rw [conv_X n hpr _ _ (rho_mul n hpr ι hi) (rho_mul n hpr ι hi) (rho_one n hpr ι hi) (rho_zero n ι) (rho_sum n hpr ι hi) (fun b => (rho_iv n hpr ι hi b).symm), rho_neg1 n hpr ι hi]

theorem E2gen (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ψ : Zp (4 * n + 3 + 1) → Int × Int) (hm : ∀ x y, ψ ((ring (4 * n + 3 + 1)).mul x y) = (Cyclo4.cyc4 LibInt.intR).mul (ψ x) (ψ y)) (r : Zp (4 * n + 3 + 1) → Int × Int)
    (hr : ∀ c, (Cyclo4.cyc4 LibInt.intR).mul (ψ c) (ψ c) = r c) (hr0 : r (ring (4 * n + 3 + 1)).zero = (Cyclo4.cyc4 LibInt.intR).zero) (hsr : sumK (Cyclo4.cyc4 LibInt.intR) r (LL n) = (Cyclo4.cyc4 LibInt.intR).zero) :
    gmul (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (Gq n ψ) (Gq n ψ) = gmul (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (mono (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (Jq n ψ)) (Gq n r) :=
  ext (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) _ _ (fun c => by
    rw [gt_sq, JacobiNorm.mono0_mulg]
    unfold Gq; rw [gt_tb]
    by_cases hc : c = (ring (4 * n + 3 + 1)).zero
    · rw [hc, S_zero' n ψ hm, hr0, sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ hr, hsr]; lib_ring
    · rw [S_ne' n hpr ψ hm c hc, hr]; lib_ring)

theorem gconj_mul (x y : Int × Int) : gconj ((Cyclo4.cyc4 LibInt.intR).mul x y) = (Cyclo4.cyc4 LibInt.intR).mul (gconj x) (gconj y) := by
  apply Prod.ext
  · show x.1 * y.1 + -(x.2 * y.2) = x.1 * y.1 + -(-x.2 * -y.2)
    lib_int
  · show -(x.1 * y.2 + x.2 * y.1) = x.1 * -y.2 + -x.2 * y.1
    lib_int

theorem gconj_sum {A : Type} (f : A → Int × Int) : ∀ l : List A, gconj (sumK (Cyclo4.cyc4 LibInt.intR) f l) = sumK (Cyclo4.cyc4 LibInt.intR) (fun a => gconj (f a)) l
  | [] => rfl
  | a :: l => by
    show gconj ((Cyclo4.cyc4 LibInt.intR).add (f a) (sumK (Cyclo4.cyc4 LibInt.intR) f l)) = (Cyclo4.cyc4 LibInt.intR).add (gconj (f a)) (sumK (Cyclo4.cyc4 LibInt.intR) (fun a => gconj (f a)) l)
    rw [← gconj_sum f l]
    apply Prod.ext
    · rfl
    · show -((f a).2 + (sumK (Cyclo4.cyc4 LibInt.intR) f l).2) = -(f a).2 + -(sumK (Cyclo4.cyc4 LibInt.intR) f l).2
      lib_int

theorem Jb_conj (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) : Jq n (chib n ι) = gconj (Jq n (chi4 n ι)) := by
  unfold Jq; rw [gconj_sum]
  exact sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun t => by unfold chib; rw [gconj_mul, chi_ivq n hpr ι hi, chi_ivq n hpr ι hi]) _

theorem sum_oneq : ∀ k, sumK (Cyclo4.cyc4 LibInt.intR) (fun _ : Zp (4 * n + 3 + 1) => (Cyclo4.cyc4 LibInt.intR).one) (CMInert.allZ (4 * n + 3 + 1) k) = (Int.ofNat k, 0)
  | 0 => rfl
  | k + 1 => by
    show sumK (Cyclo4.cyc4 LibInt.intR) (fun _ : Zp (4 * n + 3 + 1) => (Cyclo4.cyc4 LibInt.intR).one) (CMInert.allZ (4 * n + 3 + 1) k ++ [mk (4 * n + 3 + 1) k]) = _
    rw [sumK_append, sum_oneq k]
    rfl

/-- **N(J) = p**: the quartic Jacobi sum J = a + bi has a² + b² = p. -/
theorem quart_norm (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) : (Jq n (chi4 n ι)).1 * (Jq n (chi4 n ι)).1 + (Jq n (chi4 n ι)).2 * (Jq n (chi4 n ι)).2 = Int.ofNat (4 * n + 3 + 1 + 1) := by
  have h2 := E2gen n hpr _ (chi4_mul n hpr ι hi) (rho n ι) (fun c => rfl) (rho_zero n ι) (rho_sum n hpr ι hi)
  have h3 := E2gen n hpr _ (chib_mul n hpr ι hi) (rho n ι) (fun c => rho_iv n hpr ι hi c) (rho_zero n ι) (rho_sum n hpr ι hi)
  have h1 := E1 n hpr ι hi
  have h4 := E4 n hpr ι hi
  have hcm : (Cyclo4.cyc4 LibInt.intR).mul (chib n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) (chib n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) = (Cyclo4.cyc4 LibInt.intR).one := by
    unfold chib; rw [show (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι (ivq n ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one))) (chi4 n ι (ivq n ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one))) = rho n ι (ivq n ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) from rfl, rho_iv n hpr ι hi, rho_neg1 n hpr ι hi]
  let G := gring (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1)
  have key : gmul (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (mono (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero ((Cyclo4.cyc4 LibInt.intR).mul (Jq n (chi4 n ι)) (Jq n (chib n ι)))) (Xq n) = gmul (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (mono (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (Ppq n)) (Xq n) := by
    have L : G.mul (G.mul (Gq n (chi4 n ι)) (Gq n (chi4 n ι))) (G.mul (Gq n (chib n ι)) (Gq n (chib n ι)))
        = G.mul (G.mul (Gq n (chi4 n ι)) (Gq n (chib n ι))) (G.mul (Gq n (chi4 n ι)) (Gq n (chib n ι))) := by lib_ring
    have h2' : G.mul (Gq n (chi4 n ι)) (Gq n (chi4 n ι)) = G.mul (mono (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (Jq n (chi4 n ι))) (Gq n (rho n ι)) := h2
    have h3' : G.mul (Gq n (chib n ι)) (Gq n (chib n ι)) = G.mul (mono (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (Jq n (chib n ι))) (Gq n (rho n ι)) := h3
    have h1' : G.mul (Gq n (chi4 n ι)) (Gq n (chib n ι)) = G.mul (mono (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (chib n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one))) (Xq n) := h1
    have h4' : G.mul (Gq n (rho n ι)) (Gq n (rho n ι)) = G.mul (mono (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (Cyclo4.cyc4 LibInt.intR).one) (Xq n) := h4
    have hX' : G.mul (Xq n) (Xq n) = G.mul (mono (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (Ppq n)) (Xq n) := XXq n
    have m2 : ∀ s t, G.mul (mono (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero s) (mono (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero t) = mono (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero ((Cyclo4.cyc4 LibInt.intR).mul s t) := fun s t => by show gmul (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) _ _ = _; rw [mono_mul, show (ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).zero (ring (4 * n + 3 + 1)).zero = (ring (4 * n + 3 + 1)).zero by lib_ring]
    rw [h2', h3', h1'] at L
    rw [show G.mul (G.mul (mono (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (Jq n (chi4 n ι))) (Gq n (rho n ι))) (G.mul (mono (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (Jq n (chib n ι))) (Gq n (rho n ι)))
        = G.mul (G.mul (mono (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (Jq n (chi4 n ι))) (mono (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (Jq n (chib n ι)))) (G.mul (Gq n (rho n ι)) (Gq n (rho n ι))) by lib_ring,
      h4', m2, show G.mul (G.mul (mono (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (chib n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one))) (Xq n)) (G.mul (mono (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (chib n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one))) (Xq n))
        = G.mul (G.mul (mono (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (chib n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one))) (mono (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (chib n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)))) (G.mul (Xq n) (Xq n)) by lib_ring,
      hX', m2, hcm, show G.mul (mono (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero ((Cyclo4.cyc4 LibInt.intR).mul (Jq n (chi4 n ι)) (Jq n (chib n ι)))) (G.mul (mono (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (Cyclo4.cyc4 LibInt.intR).one) (Xq n))
        = G.mul (G.mul (mono (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero ((Cyclo4.cyc4 LibInt.intR).mul (Jq n (chi4 n ι)) (Jq n (chib n ι)))) (mono (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (Cyclo4.cyc4 LibInt.intR).one)) (Xq n) by lib_ring,
      m2, show G.mul (mono (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (Cyclo4.cyc4 LibInt.intR).one) (G.mul (mono (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (Ppq n)) (Xq n)) = G.mul (G.mul (mono (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (Cyclo4.cyc4 LibInt.intR).one) (mono (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (ring (4 * n + 3 + 1)).zero (Ppq n))) (Xq n) by lib_ring,
      m2, (Cyclo4.cyc4 LibInt.intR).mul_comm _ (Cyclo4.cyc4 LibInt.intR).one, (Cyclo4.cyc4 LibInt.intR).one_mul, (Cyclo4.cyc4 LibInt.intR).one_mul] at L
    exact L
  have k0 := congrArg (fun u => gt (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) u (ring (4 * n + 3 + 1)).zero) key
  have k1 : (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (Jq n (chi4 n ι)) (Jq n (chib n ι))) (gt (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (Xq n) (ring (4 * n + 3 + 1)).zero) = (Cyclo4.cyc4 LibInt.intR).mul (Ppq n) (gt (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (Xq n) (ring (4 * n + 3 + 1)).zero) := by
    have := k0
    rw [JacobiNorm.mono0_mulg, JacobiNorm.mono0_mulg] at this
    exact this
  have hP : Ppq n = (Int.ofNat (4 * n + 3 + 1 + 1), 0) := sum_oneq n _
  have hX0 : gt (Cyclo4.cyc4 LibInt.intR) (4 * n + 3 + 1) (Xq n) (ring (4 * n + 3 + 1)).zero = (Int.ofNat (4 * n + 3 + 1), 0) := by
    rw [gt_Xq]; unfold delta; rw [ite_pos' _ _ rfl, (Cyclo4.cyc4 LibInt.intR).mul_comm, (Cyclo4.cyc4 LibInt.intR).one_mul, hP]
    exact Prod.ext (by show Int.ofNat (4 * n + 3 + 1) + 1 + -1 = Int.ofNat (4 * n + 3 + 1); lib_int) (by show (0 : Int) + -0 = 0; rfl)
  have hN : (Cyclo4.cyc4 LibInt.intR).mul (Jq n (chi4 n ι)) (Jq n (chib n ι)) = ((Jq n (chi4 n ι)).1 * (Jq n (chi4 n ι)).1 + (Jq n (chi4 n ι)).2 * (Jq n (chi4 n ι)).2, 0) := by
    rw [Jb_conj n hpr ι hi]
    apply Prod.ext
    · show (Jq n (chi4 n ι)).1 * (Jq n (chi4 n ι)).1 + -((Jq n (chi4 n ι)).2 * -(Jq n (chi4 n ι)).2) = (Jq n (chi4 n ι)).1 * (Jq n (chi4 n ι)).1 + (Jq n (chi4 n ι)).2 * (Jq n (chi4 n ι)).2
      lib_int
    · show (Jq n (chi4 n ι)).1 * -(Jq n (chi4 n ι)).2 + (Jq n (chi4 n ι)).2 * (Jq n (chi4 n ι)).1 = 0
      lib_int
  rw [hX0, hN, hP] at k1
  have k2 := congrArg Prod.fst k1
  change _ * Int.ofNat (4 * n + 3 + 1) + -(0 * 0) = Int.ofNat (4 * n + 3 + 1 + 1) * Int.ofNat (4 * n + 3 + 1) + -(0 * 0) at k2
  apply JacobiNorm.int_cancel _ _ (4 * n + 3)
  rw [show ((Jq n (chi4 n ι)).1 * (Jq n (chi4 n ι)).1 + (Jq n (chi4 n ι)).2 * (Jq n (chi4 n ι)).2) * Int.ofNat (4 * n + 3 + 1)
      = ((Jq n (chi4 n ι)).1 * (Jq n (chi4 n ι)).1 + (Jq n (chi4 n ι)).2 * (Jq n (chi4 n ι)).2) * Int.ofNat (4 * n + 3 + 1) + -(0 * 0) by lib_int, k2]
  lib_int

end QuartJacobi

#print axioms QuartJacobi.ivq_mul
#print axioms QuartJacobi.ivq_iv
#print axioms QuartJacobi.S_ne'
#print axioms QuartJacobi.S_zero'
#print axioms QuartJacobi.D_ne'
#print axioms QuartJacobi.D_zero'
#print axioms QuartJacobi.chi_one
#print axioms QuartJacobi.chi_ivq
#print axioms QuartJacobi.rho_mul
#print axioms QuartJacobi.chib_mul
#print axioms QuartJacobi.rho_iv
#print axioms QuartJacobi.rho_sum
#print axioms QuartJacobi.gt_Xq
#print axioms QuartJacobi.XXq
#print axioms QuartJacobi.convq
#print axioms QuartJacobi.gt_sq
#print axioms QuartJacobi.chib_sum
#print axioms QuartJacobi.conv_X
#print axioms QuartJacobi.E1
#print axioms QuartJacobi.E4
#print axioms QuartJacobi.E2gen
#print axioms QuartJacobi.gconj_mul
#print axioms QuartJacobi.gconj_sum
#print axioms QuartJacobi.Jb_conj
#print axioms QuartJacobi.sum_oneq
#print axioms QuartJacobi.quart_norm
