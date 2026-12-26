/-
  ym/TuranAll — T45, MK-dec step N1, assembly: from the one-step inequality at every level to a v-good reference list.
  The reference is given by x_k = (k+1) u_k, u_{k+1} = r_k u_k, r_{k+1} = rho_k r_k.
    Core       r2 ((κ+2)² − (κ+1)(κ+3)ρ) ≤ (κ+1)² − κ(κ+2)ρ'   (conclusion of TuranSeg.seg and TuranSeg2.seg2)
    vv_core    Core at κ = m+1 with r_{m+1}², rho_{m+1}, rho_m gives HalfRatio.VV at m (no division)
    base_core  Core at κ = 0 gives the base condition x_1² ≤ (x_0 + x_2) x_0
    keep_a     r² ≤ ρ^n and 0 ≤ ρ ≤ σ give (ρ r)² ≤ σ^(n+2): the size hypothesis passes to the next level unless ρ drops
    core_drop  Core from seg2 at level m+1;  core_base: Core at κ = 0 from r_0² ≤ rho_0³
    good_core  a list with these coefficients and Core at every level is L1Full.Good
    anon_core  r_k ≤ 1 for all k gives FlowStep.ANoninc
  A truncated list is covered by taking rho = 0 at its last level (Core there is a separate hypothesis).
  Lean 4 core only, no axioms.
-/
import ym.TuranSeg2
import ym.L1Full
import ym.FlowStep

namespace TuranAll

open YMChain LinkIntegral SU2Char UVRec HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the one-step inequality -/
def Core (κ r2 ρ ρ' : R) : Prop :=
  O.le (K.mul r2 (K.add (K.mul (K.add κ (K.add K.one K.one)) (K.add κ (K.add K.one K.one)))
      (K.neg (K.mul (K.mul (K.add κ K.one) (K.add κ (K.add (K.add K.one K.one) K.one))) ρ))))
    (K.add (K.mul (K.add κ K.one) (K.add κ K.one)) (K.neg (K.mul (K.mul κ (K.add κ (K.add K.one K.one))) ρ')))

theorem suc (n : Nat) : cN K (n + 1) = K.add (cN K n) K.one := by
  unfold SU2Char.cN
  show K.add K.one _ = _
  lib_ring

theorem cN0 : cN K 0 = K.zero := by
  unfold SU2Char.cN
  rfl

theorem cN_plus (a : Nat) : ∀ b, cN K (a + b) = K.add (cN K a) (cN K b)
  | 0 => by
    show cN K a = _
    rw [cN0]; lib_ring
  | b + 1 => by
    show cN K ((a + b) + 1) = _
    rw [suc, suc, cN_plus a b]; lib_ring

/-- **Core at κ = m + 1 is VV at m** -/
theorem vv_core (x u r ρ : Nat → R) (hx : ∀ k, x k = K.mul (cN K (k + 1)) (u k)) (hu : ∀ k, u (k + 1) = K.mul (r k) (u k))
    (hr : ∀ k, r (k + 1) = K.mul (ρ k) (r k)) (u0 : ∀ k, O.le K.zero (u k)) (m : Nat)
    (h : Core K O (cN K (m + 1)) (K.mul (r (m + 1)) (r (m + 1))) (ρ (m + 1)) (ρ m)) : HalfRatio.VV K O x m := by
  have w := O.mul_nonneg _ _ (O.mul_nonneg _ _ (u0 (m + 1)) (u0 (m + 1))) (to_sub K O _ _ h)
  unfold HalfRatio.VV
  rw [hx m, hx (m + 1), hx (m + 2), hx (m + 3), suc K (m + 3), suc K (m + 2), suc K (m + 1), hu (m + 2), hu (m + 1),
    hr (m + 1)]
  rw [hu m, hr m] at w
  rw [hu m, hr m]
  generalize cN K (m + 1) = κ at w ⊢
  generalize u m = v at w ⊢
  generalize r m = a at w ⊢
  generalize ρ m = s at w ⊢
  generalize ρ (m + 1) = t at w ⊢
  exact of_cert K O _ _ _ w (by lib_ring)

/-- **Core at κ = 0 is the base condition** -/
theorem base_core (x u r ρ : Nat → R) (hx : ∀ k, x k = K.mul (cN K (k + 1)) (u k)) (hu : ∀ k, u (k + 1) = K.mul (r k) (u k))
    (hr : ∀ k, r (k + 1) = K.mul (ρ k) (r k)) (u0 : ∀ k, O.le K.zero (u k)) (s : R)
    (h : Core K O K.zero (K.mul (r 0) (r 0)) (ρ 0) s) :
    O.le (K.mul (x 1) (x 1)) (K.mul (K.add (x 0) (x 2)) (x 0)) := by
  have w := O.mul_nonneg _ _ (O.mul_nonneg _ _ (u0 0) (u0 0)) (to_sub K O _ _ h)
  rw [hx 0, hx 1, hx 2, suc K 2, suc K 1, suc K 0, cN0, hu 1, hu 0, hr 0]
  generalize u 0 = v at w ⊢
  generalize r 0 = a at w ⊢
  generalize ρ 0 = t at w ⊢
  exact of_cert K O _ _ _ w (by lib_ring)

theorem pw_mono (h1 : O.le K.zero K.one) (a b : R) (ha : O.le K.zero a) (hab : O.le a b) :
    ∀ n, O.le (pwR K a n) (pwR K b n)
  | 0 => O.le_refl _
  | n + 1 => by
    show O.le (K.mul (pwR K a n) a) (K.mul (pwR K b n) b)
    have s1 := O.mul_le_mul_right _ _ _ (pw_mono h1 a b ha hab n) ha
    have s2 := O.mul_le_mul_right _ _ _ hab (AreaLower.pw_nn K O b (O.le_trans _ _ _ ha hab) h1 n)
    refine O.le_trans _ _ _ s1 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s2 (TripleE.le_of_eq' K O _ _ ?_)))
    · lib_ring
    · lib_ring

/-- **the size hypothesis passes to the next level** when the ratio-of-ratios does not drop -/
theorem keep_a (h1 : O.le K.zero K.one) (r ρ σ : R) (n : Nat) (hρ : O.le K.zero ρ) (hσ : O.le ρ σ)
    (h : O.le (K.mul r r) (pwR K ρ n)) : O.le (K.mul (K.mul ρ r) (K.mul ρ r)) (pwR K σ (n + 2)) := by
  have s := O.mul_le_mul_right _ _ _ h (O.mul_nonneg _ _ hρ hρ)
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_)
    (pw_mono K O h1 ρ σ hρ hσ (n + 2))))
  · lib_ring
  · show _ = K.mul (K.mul (pwR K ρ n) ρ) ρ
    lib_ring

/-- the drop allowance of seg2 at κ, n = 2κ + 3 -/
def Allow (κ N y δ : R) : Prop :=
  O.le (K.mul (K.mul κ (K.add κ (K.add K.one K.one))) (K.mul δ
      (K.add (K.add K.one K.one) (K.add (K.mul (K.add N N) y) (K.mul (K.mul N (K.add N K.one)) (K.mul y y))))))
    (K.mul (K.mul y y) (K.add (K.mul N (K.add N K.one)) (K.mul (K.add N N) (K.mul κ (K.add κ (K.add K.one K.one))))))

theorem level_n (k : Nat) : cN K (k + k + 3) = K.add (K.add (cN K k) (cN K k)) (K.add (K.add K.one K.one) K.one) := by
  rw [suc K (k + k + 2), suc K (k + k + 1), suc K (k + k), cN_plus]; lib_ring

/-- Core at level k from the size hypothesis and the drop allowance -/
theorem core_drop (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (k : Nat) (r ρ ρ' y δ : R) (hy : O.le K.zero y)
    (hρ : O.le K.zero ρ) (hρy : K.add ρ y = K.one) (ha : O.le (K.mul r r) (pwR K ρ (k + k + 3))) (hd : O.le ρ' (K.add ρ δ))
    (hδ : Allow K O (cN K k) (cN K (k + k + 3)) y δ) : Core K O (cN K k) (K.mul r r) ρ ρ' :=
  TuranSeg2.seg2 K O h1 h10 (cN K k) y ρ ρ' δ (K.mul r r) (k + k + 3) (SU2CharExp.cN_nn K O h1 k) hy hρ hρy (level_n K k) ha hd hδ

/-- Core at κ = 0 from r_0² ≤ rho_0³ -/
theorem core_base (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (r ρ y : R) (hy : O.le K.zero y)
    (hρ : O.le K.zero ρ) (hρy : K.add ρ y = K.one) (ha : O.le (K.mul r r) (pwR K ρ 3)) : Core K O K.zero (K.mul r r) ρ ρ :=
  TuranSeg.seg K O h1 h10 K.zero y ρ (K.mul r r) 3 (O.le_refl _) hy hρ hρy
    (by rw [suc K 2, suc K 1, suc K 0, cN0]; lib_ring) ha

/-- **a reference list with Core at every level is v-good** -/
theorem good_core (X : List R) (u r ρ : Nat → R) (hx : ∀ k, co K X k = K.mul (cN K (k + 1)) (u k))
    (hu : ∀ k, u (k + 1) = K.mul (r k) (u k)) (hr : ∀ k, r (k + 1) = K.mul (ρ k) (r k)) (h1 : O.le K.zero K.one)
    (u0 : ∀ k, O.le K.zero (u k)) (hne : ∀ k, k < X.length → co K X k ≠ K.zero) (s : R)
    (hb : Core K O K.zero (K.mul (r 0) (r 0)) (ρ 0) s)
    (hc : ∀ m, Core K O (cN K (m + 1)) (K.mul (r (m + 1)) (r (m + 1))) (ρ (m + 1)) (ρ m)) : L1Full.Good K O X :=
  ⟨fun j => by rw [hx j]; exact O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (u0 j), hne,
    fun m => vv_core K O (co K X) u r ρ hx hu hr u0 m (hc m), base_core K O (co K X) u r ρ hx hu hr u0 s hb⟩

/-- **a_n = x_n/(n+1) is nonincreasing** when all ratios are at most 1 -/
theorem anon_core (X : List R) (u r : Nat → R) (hx : ∀ k, co K X k = K.mul (cN K (k + 1)) (u k))
    (hu : ∀ k, u (k + 1) = K.mul (r k) (u k)) (h1 : O.le K.zero K.one) (u0 : ∀ k, O.le K.zero (u k))
    (r1 : ∀ k, O.le (r k) K.one) : FlowStep.ANoninc K O X := by
  intro k
  have c := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 (k + 1)) (SU2CharExp.cN_nn K O h1 (k + 2))
  have w := O.mul_le_mul_right _ _ _ (r1 k) (O.mul_nonneg _ _ (u0 k) c)
  rw [hx k, hx (k + 1), hu k]
  show O.le (K.mul (K.mul (cN K (k + 2)) (K.mul (r k) (u k))) (cN K (k + 1))) _
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ ?_))
  · lib_ring
  · lib_ring

end TuranAll

#print axioms TuranAll.suc
#print axioms TuranAll.cN0
#print axioms TuranAll.cN_plus
#print axioms TuranAll.vv_core
#print axioms TuranAll.base_core
#print axioms TuranAll.pw_mono
#print axioms TuranAll.keep_a
#print axioms TuranAll.level_n
#print axioms TuranAll.core_drop
#print axioms TuranAll.core_base
#print axioms TuranAll.good_core
#print axioms TuranAll.anon_core
