/-
  ym/TwCost — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 50): the cost of one mode with two polarisations,
  and the exponent of one site in the form of ym/TwRun.
  a is the vector of the chords, m = |a|², U² m = 1, p = (a·e)², E = |e|², u ≤ U the inverse rate, u'² ≤ κ U², t the change of the rate with the bound of
  ym/TwPhas.site, 4 ≤ θ (2 − ρ)², η λ = 1, 4 s = 1.  P = 4 T (u³ + k u²) + u'² is the factor of t² in ym/TwLead.lead, 3 T = 1.
    young    ((2 a + e)·e)² ≤ 4 (1 + η) p + (1 + λ) E²
    t2       t² ≤ θ U² ((1 + η) p + s (1 + λ) E²)
    cost     **P t² ≤ 4 T θ (1 + η) U⁵ p + r1**, r1 = κ' θ (1 + η) U² E + (4 T U³ + κ' U²) θ U² s (1 + λ) E², κ' = 4 T k + κ
    two      **both polarisations: Σ_i (−3 u' δ_i + P t² + Q δ_i²) ≤ −U⁵ nt(α, β) + 2 r1 + Q (δ_1² + δ_2²)**, β = 8 T θ (1 + η), when
             3 δ_i = c s_i, s_1 + s_2 = E − U² p and u' c ≥ α U³
  So for twice the logarithm β is 8/3 up to the factor θ (1 + η), and α is 3 when u' c ≈ 3 U³.  The size of u' c, and the sum over the modes of the
  term U² E, are not treated here.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwRun

namespace TwCost

open YMChain QBinom UVRec GaussLoss
open TwAng (ip sq3 nt)
open TwGroup (mul2)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

section
variable (e1 e2 e3 a1 a2 a3 η lam : R) (hl : K.mul η lam = K.one) (l0 : O.le K.zero lam)

include hl l0 in
theorem young : O.le (ip K e1 e2 e3 (K.add (K.mul (tw K) a1) e1) (K.add (K.mul (tw K) a2) e2) (K.add (K.mul (tw K) a3) e3))
    (K.add (K.mul (fo K) (K.mul (K.add K.one η) (ip K e1 e2 e3 a1 a2 a3))) (K.mul (K.add K.one lam) (K.mul (sq3 K e1 e2 e3) (sq3 K e1 e2 e3)))) := by
  have f : ip K e1 e2 e3 (K.add (K.mul (tw K) a1) e1) (K.add (K.mul (tw K) a2) e2) (K.add (K.mul (tw K) a3) e3) =
      K.mul (K.add (K.mul (tw K) (K.add (K.mul a1 e1) (K.add (K.mul a2 e2) (K.mul a3 e3)))) (sq3 K e1 e2 e3))
        (K.add (K.mul (tw K) (K.add (K.mul a1 e1) (K.add (K.mul a2 e2) (K.mul a3 e3)))) (sq3 K e1 e2 e3)) := by
    have g : K.add (K.mul (K.add (K.mul (tw K) a1) e1) e1) (K.add (K.mul (K.add (K.mul (tw K) a2) e2) e2) (K.mul (K.add (K.mul (tw K) a3) e3) e3)) =
        K.add (K.mul (tw K) (K.add (K.mul a1 e1) (K.add (K.mul a2 e2) (K.mul a3 e3)))) (sq3 K e1 e2 e3) := by
      unfold sq3
      generalize tw K = t
      lib_ring
    unfold ip
    rw [g]
  have g2 : ip K e1 e2 e3 a1 a2 a3 = K.mul (K.add (K.mul a1 e1) (K.add (K.mul a2 e2) (K.mul a3 e3))) (K.add (K.mul a1 e1) (K.add (K.mul a2 e2) (K.mul a3 e3))) := rfl
  rw [f, g2]
  generalize K.add (K.mul a1 e1) (K.add (K.mul a2 e2) (K.mul a3 e3)) = v
  generalize sq3 K e1 e2 e3 = E
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ l0 (TwistGap.sq0 K O (K.add (K.mul (tw K) (K.mul η v)) (K.neg E)))) ?_
  have h : K.mul lam (K.mul (K.add (K.mul (tw K) (K.mul η v)) (K.neg E)) (K.add (K.mul (tw K) (K.mul η v)) (K.neg E))) =
      K.add (K.mul (K.mul η lam) (K.add (K.mul (K.mul (tw K) (tw K)) (K.mul η (K.mul v v))) (K.neg (K.mul (K.mul (tw K) (tw K)) (K.mul v E))))) (K.mul lam (K.mul E E)) := by
    unfold tw
    lib_ring
  rw [h, hl]
  unfold fo tw
  lib_ring
end

variable (e1 e2 e3 a1 a2 a3 η lam ρ θ s U u u' t T k κ : R) (hl : K.mul η lam = K.one) (l0 : O.le K.zero lam) (η0 : O.le K.zero η) (th0 : O.le K.zero θ)
  (hθ : O.le (fo K) (K.mul θ (K.mul (K.add (tw K) (K.neg ρ)) (K.add (tw K) (K.neg ρ))))) (hs : K.mul (fo K) s = K.one) (s0 : O.le K.zero s)
  (u0 : O.le K.zero u) (hu : O.le u U)
  (ht : O.le (K.mul (K.mul (K.add (tw K) (K.neg ρ)) (K.add (tw K) (K.neg ρ))) (K.mul t t))
    (K.mul (K.mul u u) (ip K e1 e2 e3 (K.add (K.mul (tw K) a1) e1) (K.add (K.mul (tw K) a2) e2) (K.add (K.mul (tw K) a3) e3))))

/-- the bound of t² -/
def X : R := K.mul (K.mul θ (K.mul U U)) (K.add (K.mul (K.add K.one η) (ip K e1 e2 e3 a1 a2 a3)) (K.mul (K.mul s (K.add K.one lam)) (K.mul (sq3 K e1 e2 e3) (sq3 K e1 e2 e3))))

include hl l0 η0 th0 hθ hs s0 u0 hu ht in
/-- **the change of the rate** -/
theorem t2 (h1 : O.le K.zero K.one) : O.le (K.mul t t) (X K e1 e2 e3 a1 a2 a3 η lam θ s U) := by
  have tt := TwistGap.sq0 K O t
  have uu := mul2 K O _ _ _ _ u0 u0 hu hu
  have y := young K O e1 e2 e3 a1 a2 a3 η lam hl l0
  have p0 := TwistGap.sq0 K O (K.add (K.mul a1 e1) (K.add (K.mul a2 e2) (K.mul a3 e3)))
  have f0 : O.le K.zero (fo K) := nn_add K O _ _ (nn_add K O _ _ h1 h1) (nn_add K O _ _ h1 h1)
  have Y0 : O.le K.zero (K.add (K.mul (fo K) (K.mul (K.add K.one η) (ip K e1 e2 e3 a1 a2 a3))) (K.mul (K.add K.one lam) (K.mul (sq3 K e1 e2 e3) (sq3 K e1 e2 e3)))) :=
    nn_add K O _ _ (O.mul_nonneg _ _ f0 (O.mul_nonneg _ _ (nn_add K O _ _ h1 η0) p0)) (O.mul_nonneg _ _ (nn_add K O _ _ h1 l0) (TwistGap.sq0 K O _))
  have a := O.mul_nonneg _ _ tt (to_sub K O _ _ hθ)
  have b := O.mul_nonneg _ _ th0 (to_sub K O _ _ ht)
  have c := O.mul_nonneg _ _ th0 (O.mul_nonneg _ _ (TwistGap.sq0 K O u) (to_sub K O _ _ y))
  have d := O.mul_nonneg _ _ th0 (O.mul_nonneg _ _ Y0 (to_sub K O _ _ uu))
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ s0 (nn_add K O _ _ (nn_add K O _ _ a b) (nn_add K O _ _ c d))) ?_
  unfold X
  generalize ip K e1 e2 e3 (K.add (K.mul (tw K) a1) e1) (K.add (K.mul (tw K) a2) e2) (K.add (K.mul (tw K) a3) e3) = p'
  generalize ip K e1 e2 e3 a1 a2 a3 = p
  generalize sq3 K e1 e2 e3 = E
  generalize K.mul (K.add (tw K) (K.neg ρ)) (K.add (tw K) (K.neg ρ)) = q
  have e : ∀ f : R, K.mul s (K.add (K.add (K.mul (K.mul t t) (K.add (K.mul θ q) (K.neg f))) (K.mul θ (K.add (K.mul (K.mul u u) p') (K.neg (K.mul q (K.mul t t))))))
      (K.add (K.mul θ (K.mul (K.mul u u) (K.add (K.add (K.mul f (K.mul (K.add K.one η) p)) (K.mul (K.add K.one lam) (K.mul E E))) (K.neg p'))))
        (K.mul θ (K.mul (K.add (K.mul f (K.mul (K.add K.one η) p)) (K.mul (K.add K.one lam) (K.mul E E))) (K.add (K.mul U U) (K.neg (K.mul u u))))))) =
      K.add (K.mul (K.mul f s) (K.add (K.mul (K.mul θ (K.mul U U)) (K.mul (K.add K.one η) p)) (K.neg (K.mul t t)))) (K.mul (K.mul θ (K.mul U U)) (K.mul (K.mul s (K.add K.one lam)) (K.mul E E))) := fun f => by lib_ring
  rw [e, hs]
  lib_ring

/-- the factor of t² -/
def Pc : R := K.add (K.mul (K.mul (fo K) T) (K.add (K.mul u (K.mul u u)) (K.mul k (K.mul u u)))) (K.mul u' u')
/-- the error of one polarisation -/
def r1 : R := K.add (K.mul (K.add (K.mul (K.mul (fo K) T) k) κ) (K.mul (K.mul θ (K.add K.one η)) (K.mul (K.mul U U) (sq3 K e1 e2 e3))))
  (K.mul (K.add (K.mul (K.mul (fo K) T) (K.mul U (K.mul U U))) (K.mul (K.add (K.mul (K.mul (fo K) T) k) κ) (K.mul U U)))
    (K.mul (K.mul θ (K.mul U U)) (K.mul (K.mul s (K.add K.one lam)) (K.mul (sq3 K e1 e2 e3) (sq3 K e1 e2 e3)))))

variable (T0 : O.le K.zero T) (k0 : O.le K.zero k) (κ0 : O.le K.zero κ) (hκ : O.le (K.mul u' u') (K.mul κ (K.mul U U))) (hU : K.mul (K.mul U U) (sq3 K a1 a2 a3) = K.one)

include hl l0 η0 th0 hθ hs s0 u0 hu ht T0 k0 κ0 hκ hU in
/-- **the cost of one polarisation** -/
theorem cost (h1 : O.le K.zero K.one) : O.le (K.mul (Pc K u u' T k) (K.mul t t))
    (K.add (K.mul (K.mul (K.mul (fo K) T) (K.mul θ (K.add K.one η))) (K.mul (K.mul U (K.mul (K.mul U U) (K.mul U U))) (ip K e1 e2 e3 a1 a2 a3))) (r1 K e1 e2 e3 η lam θ s U T k κ)) := by
  have f0 : O.le K.zero (fo K) := nn_add K O _ _ (nn_add K O _ _ h1 h1) (nn_add K O _ _ h1 h1)
  have uu := mul2 K O _ _ _ _ u0 u0 hu hu
  have u2 := O.mul_nonneg _ _ u0 u0
  have u3 := mul2 K O _ _ _ _ u0 u2 hu uu
  have ft := O.mul_nonneg _ _ f0 T0
  have P0 : O.le K.zero (Pc K u u' T k) := nn_add K O _ _ (O.mul_nonneg _ _ ft (nn_add K O _ _ (O.mul_nonneg _ _ u0 u2) (O.mul_nonneg _ _ k0 u2))) (TwistGap.sq0 K O u')
  have P1 : O.le (Pc K u u' T k) (K.add (K.mul (K.mul (fo K) T) (K.mul U (K.mul U U))) (K.mul (K.add (K.mul (K.mul (fo K) T) k) κ) (K.mul U U))) := by
    refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ ft (nn_add K O _ _ (to_sub K O _ _ u3) (O.mul_nonneg _ _ k0 (to_sub K O _ _ uu)))) (to_sub K O _ _ hκ)) ?_
    unfold Pc
    generalize K.mul (fo K) T = f
    lib_ring
  have a := mul2 K O _ _ _ _ P0 (TwistGap.sq0 K O t) P1 (t2 K O e1 e2 e3 a1 a2 a3 η lam ρ θ s U u t hl l0 η0 th0 hθ hs s0 u0 hu ht h1)
  refine O.le_trans _ _ _ a ?_
  have c := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (nn_add K O _ _ (O.mul_nonneg _ _ ft k0) κ0) (TwistGap.sq0 K O U)) (O.mul_nonneg _ _ th0 (nn_add K O _ _ h1 η0)))
    (O.mul_nonneg _ _ (TwistGap.sq0 K O U) (TwOrb.cs K O e1 e2 e3 a1 a2 a3))
  refine of_cert K O _ _ _ c ?_
  unfold r1 X
  revert hU
  generalize ip K e1 e2 e3 a1 a2 a3 = p
  generalize sq3 K e1 e2 e3 = E
  generalize sq3 K a1 a2 a3 = m
  generalize K.mul (fo K) T = f
  intro hU
  have e : K.mul (K.mul U U) (K.add (K.mul m E) (K.neg p)) = K.add (K.mul (K.mul (K.mul U U) m) E) (K.neg (K.mul (K.mul U U) p)) := by lib_ring
  rw [e, hU]
  lib_ring

include hl l0 η0 th0 hθ hs s0 u0 hu ht T0 k0 κ0 hκ hU in
/-- **one mode with two polarisations** -/
theorem two (h1 : O.le K.zero K.one) (α c Q δ1 δ2 s1 s2 : R) (hc : O.le (K.mul α (K.mul U (K.mul U U))) (K.mul u' c))
    (g1 : K.mul (K.add K.one (tw K)) δ1 = K.mul c s1) (g2 : K.mul (K.add K.one (tw K)) δ2 = K.mul c s2)
    (sm : K.add s1 s2 = K.add (sq3 K e1 e2 e3) (K.neg (K.mul (K.mul U U) (ip K e1 e2 e3 a1 a2 a3)))) :
    O.le (K.add (K.add (K.add (K.neg (K.mul (K.add K.one (tw K)) (K.mul u' δ1))) (K.mul (Pc K u u' T k) (K.mul t t))) (K.mul Q (K.mul δ1 δ1)))
        (K.add (K.add (K.neg (K.mul (K.add K.one (tw K)) (K.mul u' δ2))) (K.mul (Pc K u u' T k) (K.mul t t))) (K.mul Q (K.mul δ2 δ2))))
      (K.add (K.neg (K.mul (K.mul U (K.mul (K.mul U U) (K.mul U U))) (nt K e1 e2 e3 α (K.mul (tw K) (K.mul (K.mul (fo K) T) (K.mul θ (K.add K.one η)))) a1 a2 a3)))
        (K.add (K.mul (tw K) (r1 K e1 e2 e3 η lam θ s U T k κ)) (K.mul Q (K.add (K.mul δ1 δ1) (K.mul δ2 δ2))))) := by
  have t0 : O.le K.zero (tw K) := nn_add K O _ _ h1 h1
  have b := cost K O e1 e2 e3 a1 a2 a3 η lam ρ θ s U u u' t T k κ hl l0 η0 th0 hθ hs s0 u0 hu ht T0 k0 κ0 hκ hU h1
  have m := TwMode2.mode K O e1 e2 e3 a1 a2 a3 α (K.mul (tw K) (K.mul (K.mul (fo K) T) (K.mul θ (K.add K.one η)))) U (K.mul u' c)
    (K.add (K.mul (tw K) (K.mul (Pc K u u' T k) (K.mul t t))) (K.mul Q (K.add (K.mul δ1 δ1) (K.mul δ2 δ2))))
    (K.add (K.mul (tw K) (r1 K e1 e2 e3 η lam θ s U T k κ)) (K.mul Q (K.add (K.mul δ1 δ1) (K.mul δ2 δ2)))) hU hc (by
      refine of_cert K O _ _ _ (O.mul_nonneg _ _ t0 (to_sub K O _ _ b)) ?_
      generalize ip K e1 e2 e3 a1 a2 a3 = p
      generalize r1 K e1 e2 e3 η lam θ s U T k κ = r
      generalize K.mul (Pc K u u' T k) (K.mul t t) = z
      generalize K.mul Q (K.add (K.mul δ1 δ1) (K.mul δ2 δ2)) = z'
      generalize K.mul (K.mul (fo K) T) (K.mul θ (K.add K.one η)) = q
      generalize K.mul U (K.mul (K.mul U U) (K.mul U U)) = v
      generalize tw K = t'
      lib_ring)
  refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) m
  rw [← sm]
  have f : ∀ δ : R, K.mul (K.add K.one (tw K)) (K.mul u' δ) = K.mul u' (K.mul (K.add K.one (tw K)) δ) := fun δ => by
    generalize K.add K.one (tw K) = w
    lib_ring
  rw [f, f, g1, g2]
  generalize K.mul (Pc K u u' T k) (K.mul t t) = z
  unfold tw
  lib_ring

end TwCost
#print axioms TwCost.young
#print axioms TwCost.t2
#print axioms TwCost.cost
#print axioms TwCost.two
