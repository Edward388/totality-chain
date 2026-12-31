/-
  ym/TwSize — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 52): the size of the gain of one mode, and the
  exponent of one site when the gain falls short of α U³.
  m = |a|², m' = |a'|², a' = a + e, U² m = 1, U'² m' = 1, u' g' = 1, g'² = (1 + g') m'.
    sqle     a² ≤ b² gives a ≤ b when a has an inverse i ≥ 0
    low, up  **U' − 1 ≤ u' ≤ U'**
    inv2     U ≤ U' + L U U' when |e|² ≤ L²
    jl       **c ≥ 3 U² − x gives u' c ≥ 3 U³ − (3 U² (1 + L U U') + U' x)**
    short    the bound of ym/TwMode2.mode for a gain J ≥ α U³ − z: the error grows by z E
    two3     **ym/TwCost.two with u' c ≥ α U³ − z: both polarisations ≤ −U⁵ nt(α, β) + 2 r1 + Q (δ_1² + δ_2²) + z E**
  So α = 3 is allowed for every mode, with an error of the size U² E + L U⁴ E.  That c, the lowering of the diagonal minus the loss of the link, is
  3 U² − x with a small x is a hypothesis here.  Over every ordered commutative ring; L is any bound of |e| with an inverse.  Lean 4 core only, no axioms.
-/
import ym.TwThird

namespace TwSize

open YMChain QBinom UVRec GaussLoss
open TwAng (ip sq3 nt)
open TwGroup (mul2)
open TwCost (Pc r1)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **from squares to lengths** -/
theorem sqle (a b i : R) (a0 : O.le K.zero a) (b0 : O.le K.zero b) (i0 : O.le K.zero i) (hi : K.mul a i = K.one) (h : O.le (K.mul a a) (K.mul b b)) : O.le a b := by
  cases O.le_total a b with
  | inl g => exact g
  | inr g =>
    have d0 := to_sub K O _ _ g
    have p := O.mul_nonneg _ _ i0 (nn_add K O _ _ (to_sub K O _ _ h) (O.mul_nonneg _ _ d0 b0))
    refine of_cert K O _ _ _ p ?_
    have e : K.mul i (K.add (K.add (K.mul b b) (K.neg (K.mul a a))) (K.mul (K.add a (K.neg b)) b)) = K.mul (K.mul a i) (K.add b (K.neg a)) := by lib_ring
    rw [e, hi]
    lib_ring

section
variable (g u U m : R) (g0 : O.le K.zero g) (u0 : O.le K.zero u) (U0 : O.le K.zero U) (m0 : O.le K.zero m) (hu : K.mul u g = K.one) (hU : K.mul (K.mul U U) m = K.one)
  (hg : K.mul g g = K.mul (K.add K.one g) m)

include hu hU hg in
theorem sq : K.mul U U = K.mul (K.mul u u) (K.add K.one g) := by
  have e : K.mul U U = K.mul (K.mul U U) (K.mul (K.mul u g) (K.mul u g)) := by
    rw [hu]
    lib_ring
  have f : K.mul (K.mul U U) (K.mul (K.mul u g) (K.mul u g)) = K.mul (K.mul (K.mul U U) (K.mul u u)) (K.mul g g) := by lib_ring
  have f2 : K.mul (K.mul (K.mul U U) (K.mul u u)) (K.mul (K.add K.one g) m) = K.mul (K.mul (K.mul U U) m) (K.mul (K.mul u u) (K.add K.one g)) := by lib_ring
  rw [e, f, hg, f2, hU]
  lib_ring

include g0 u0 U0 hu hU hg in
/-- **the inverse rate is at most the inverse length** -/
theorem up : O.le u U := by
  refine sqle K O u U g u0 U0 g0 hu ?_
  rw [sq K g u U m hu hU hg]
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ (TwistGap.sq0 K O u) g0) ?_
  lib_ring

include g0 u0 U0 m0 hu hU hg in
/-- **and at least the inverse length minus one** -/
theorem low (h1 : O.le K.zero K.one) : O.le U (K.add u K.one) := by
  have q0 := nn_add K O _ _ h1 g0
  have a : O.le U (K.mul u (K.add K.one g)) := by
    refine sqle K O U _ (K.mul U m) U0 (O.mul_nonneg _ _ u0 q0) (O.mul_nonneg _ _ U0 m0) (by
      rw [← hU]
      lib_ring) ?_
    rw [sq K g u U m hu hU hg]
    refine of_cert K O _ _ _ (O.mul_nonneg _ _ (TwistGap.sq0 K O u) (O.mul_nonneg _ _ q0 g0)) ?_
    lib_ring
  refine O.le_trans _ _ _ a (R2aAbs.leq K O _ _ ?_)
  have e : K.mul u (K.add K.one g) = K.add u (K.mul u g) := by lib_ring
  rw [e, hu]
end

section
variable (a1 a2 a3 e1 e2 e3 L l U U' : R) (L0 : O.le K.zero L) (l0 : O.le K.zero l) (hl : K.mul L l = K.one) (U0 : O.le K.zero U) (U0' : O.le K.zero U')
  (hU : K.mul (K.mul U U) (sq3 K a1 a2 a3) = K.one) (hU' : K.mul (K.mul U' U') (sq3 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3)) = K.one) (hL : O.le (sq3 K e1 e2 e3) (K.mul L L))

include L0 l0 hl U0 U0' hU hU' hL in
/-- **the inverse lengths of two neighbours** -/
theorem inv2 (h1 : O.le K.zero K.one) : O.le U (K.add U' (K.mul L (K.mul U U'))) := by
  have M0 : O.le K.zero (sq3 K a1 a2 a3) := nn_add K O _ _ (TwistGap.sq0 K O a1) (nn_add K O _ _ (TwistGap.sq0 K O a2) (TwistGap.sq0 K O a3))
  have M0' : O.le K.zero (sq3 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3)) := nn_add K O _ _ (TwistGap.sq0 K O _) (nn_add K O _ _ (TwistGap.sq0 K O _) (TwistGap.sq0 K O _))
  have S0 := O.mul_nonneg _ _ U0 M0
  have S0' := O.mul_nonneg _ _ U0' M0'
  have SS : K.mul (K.mul U (sq3 K a1 a2 a3)) (K.mul U (sq3 K a1 a2 a3)) = sq3 K a1 a2 a3 := by
    revert hU
    generalize sq3 K a1 a2 a3 = m
    intro hU
    have e : K.mul (K.mul U m) (K.mul U m) = K.mul (K.mul (K.mul U U) m) m := by lib_ring
    rw [e, hU]
    lib_ring
  have SS' : K.mul (K.mul U' (sq3 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3))) (K.mul U' (sq3 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3))) = sq3 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3) := by
    revert hU'
    generalize sq3 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3) = m
    intro hU'
    have e : K.mul (K.mul U' m) (K.mul U' m) = K.mul (K.mul (K.mul U' U') m) m := by lib_ring
    rw [e, hU']
    lib_ring
  have US : K.mul U (K.mul U (sq3 K a1 a2 a3)) = K.one := by
    rw [← hU]
    lib_ring
  have US' : K.mul U' (K.mul U' (sq3 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3))) = K.one := by
    rw [← hU']
    generalize sq3 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3) = m
    lib_ring
  have cs := TwOrb.cs K O e1 e2 e3 a1 a2 a3
  have pe : ip K e1 e2 e3 a1 a2 a3 = K.mul (K.add (K.mul a1 e1) (K.add (K.mul a2 e2) (K.mul a3 e3))) (K.add (K.mul a1 e1) (K.add (K.mul a2 e2) (K.mul a3 e3))) := rfl
  have ex : sq3 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3) = K.add (K.add (sq3 K a1 a2 a3) (K.mul (tw K) (K.add (K.mul a1 e1) (K.add (K.mul a2 e2) (K.mul a3 e3))))) (sq3 K e1 e2 e3) := by
    unfold sq3 tw
    lib_ring
  rw [pe] at cs
  revert S0 S0' SS SS' US US' cs hL ex M0
  generalize K.mul U (sq3 K a1 a2 a3) = S
  generalize K.mul U' (sq3 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3)) = S'
  generalize sq3 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3) = m'
  generalize sq3 K a1 a2 a3 = m
  generalize sq3 K e1 e2 e3 = E
  generalize K.add (K.mul a1 e1) (K.add (K.mul a2 e2) (K.mul a3 e3)) = s
  intro hL M0 S0 S0' SS SS' US US' cs ex
  have sl : O.le s (K.mul S L) := by
    cases O.le_total s (K.mul S L) with
    | inl g => exact g
    | inr g =>
      have s0 := O.le_trans _ _ _ (O.mul_nonneg _ _ S0 L0) g
      refine sqle K O s _ (K.mul U l) s0 (O.mul_nonneg _ _ S0 L0) (O.mul_nonneg _ _ U0 l0) ?_ ?_
      · have d0 := to_sub K O _ _ g
        have ii : K.mul (K.mul S L) (K.mul U l) = K.one := by
          have e : K.mul (K.mul S L) (K.mul U l) = K.mul (K.mul U S) (K.mul L l) := by lib_ring
          rw [e, US, hl]
          lib_ring
        have q : O.le (K.mul s s) (K.mul (K.mul S L) (K.mul S L)) := by
          refine of_cert K O _ _ _ (nn_add K O _ _ cs (O.mul_nonneg _ _ M0 (to_sub K O _ _ hL))) ?_
          rw [← SS]
          lib_ring
        have p := O.mul_nonneg _ _ (O.mul_nonneg _ _ U0 l0) (nn_add K O _ _ (to_sub K O _ _ q) (O.mul_nonneg _ _ d0 s0))
        have z : O.le s (K.mul S L) := by
          refine of_cert K O _ _ _ p ?_
          have e : K.mul (K.mul U l) (K.add (K.add (K.mul (K.mul S L) (K.mul S L)) (K.neg (K.mul s s))) (K.mul (K.add s (K.neg (K.mul S L))) s)) = K.mul (K.mul (K.mul S L) (K.mul U l)) (K.add (K.mul S L) (K.neg s)) := by lib_ring
          rw [e, ii]
          lib_ring
        have eq := O.le_antisymm _ _ z g
        rw [eq]
        exact ii
      · refine of_cert K O _ _ _ (nn_add K O _ _ cs (O.mul_nonneg _ _ M0 (to_sub K O _ _ hL))) ?_
        rw [← SS]
        lib_ring
  have t0 : O.le K.zero (tw K) := nn_add K O _ _ h1 h1
  have tri : O.le S' (K.add S L) := by
    refine sqle K O S' _ U' S0' (nn_add K O _ _ S0 L0) U0' (by
      rw [← US']
      lib_ring) ?_
    rw [SS', ex, ← SS]
    refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ t0 (to_sub K O _ _ sl)) (to_sub K O _ _ hL)) ?_
    unfold tw
    lib_ring
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ U0 U0') (to_sub K O _ _ tri)) ?_
  have e : K.mul (K.mul U U') (K.add (K.add S L) (K.neg S')) = K.add (K.add (K.mul (K.mul U S) U') (K.mul L (K.mul U U'))) (K.neg (K.mul (K.mul U' S') U)) := by lib_ring
  rw [e, US, US']
  lib_ring
end

/-- **the size of the gain** -/
theorem jl (h1 : O.le K.zero K.one) (u' U U' L c x : R) (u0 : O.le K.zero u') (x0 : O.le K.zero x) (hlo : O.le U' (K.add u' K.one)) (hup : O.le u' U')
    (hi : O.le U (K.add U' (K.mul L (K.mul U U')))) (hc : O.le (K.add (K.mul (K.add K.one (tw K)) (K.mul U U)) (K.neg x)) c) :
    O.le (K.add (K.mul (K.add K.one (tw K)) (K.mul U (K.mul U U))) (K.neg (K.add (K.mul (K.mul (K.add K.one (tw K)) (K.mul U U)) (K.add K.one (K.mul L (K.mul U U')))) (K.mul U' x)))) (K.mul u' c) := by
  have w0 : O.le K.zero (K.mul (K.add K.one (tw K)) (K.mul U U)) := O.mul_nonneg _ _ (nn_add K O _ _ h1 (nn_add K O _ _ h1 h1)) (TwistGap.sq0 K O U)
  have a := O.mul_nonneg _ _ w0 (nn_add K O _ _ (to_sub K O _ _ hlo) (to_sub K O _ _ hi))
  refine of_cert K O _ _ _ (nn_add K O _ _ a (nn_add K O _ _ (O.mul_nonneg _ _ u0 (to_sub K O _ _ hc)) (O.mul_nonneg _ _ x0 (to_sub K O _ _ hup)))) ?_
  generalize K.add K.one (tw K) = t
  lib_ring

variable (e1 e2 e3 a1 a2 a3 : R)

/-- **a gain which falls short** -/
theorem short (α β U J z cst r : R) (z0 : O.le K.zero z) (hU : K.mul (K.mul U U) (sq3 K a1 a2 a3) = K.one)
    (hJ : O.le (K.add (K.mul α (K.mul U (K.mul U U))) (K.neg z)) J) (hc : O.le cst (K.add (K.mul β (K.mul (K.mul U (K.mul (K.mul U U) (K.mul U U))) (ip K e1 e2 e3 a1 a2 a3))) r)) :
    O.le (K.add cst (K.neg (K.mul J (K.add (sq3 K e1 e2 e3) (K.neg (K.mul (K.mul U U) (ip K e1 e2 e3 a1 a2 a3)))))))
      (K.add (K.neg (K.mul (K.mul U (K.mul (K.mul U U) (K.mul U U))) (nt K e1 e2 e3 α β a1 a2 a3))) (K.add r (K.mul z (sq3 K e1 e2 e3)))) := by
  have p0 : O.le K.zero (ip K e1 e2 e3 a1 a2 a3) := TwistGap.sq0 K O _
  have m := TwMode2.mode K O e1 e2 e3 a1 a2 a3 α β U (K.add J z) (K.add cst (K.mul z (K.add (sq3 K e1 e2 e3) (K.neg (K.mul (K.mul U U) (ip K e1 e2 e3 a1 a2 a3))))))
    (K.add r (K.mul z (sq3 K e1 e2 e3))) hU (of_cert K O _ _ _ (to_sub K O _ _ hJ) (by
      generalize K.mul α (K.mul U (K.mul U U)) = v
      lib_ring)) (by
      refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ hc) (O.mul_nonneg _ _ z0 (O.mul_nonneg _ _ (TwistGap.sq0 K O U) p0))) ?_
      generalize ip K e1 e2 e3 a1 a2 a3 = p
      generalize sq3 K e1 e2 e3 = E
      generalize K.mul U (K.mul (K.mul U U) (K.mul U U)) = v
      lib_ring)
  refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) m
  generalize K.add (sq3 K e1 e2 e3) (K.neg (K.mul (K.mul U U) (ip K e1 e2 e3 a1 a2 a3))) = v
  lib_ring

variable (η lam ρ θ s U u u' t T k κ : R) (hl : K.mul η lam = K.one) (l0 : O.le K.zero lam) (η0 : O.le K.zero η) (th0 : O.le K.zero θ)
  (hθ : O.le (fo K) (K.mul θ (K.mul (K.add (tw K) (K.neg ρ)) (K.add (tw K) (K.neg ρ))))) (hs : K.mul (fo K) s = K.one) (s0 : O.le K.zero s)
  (u0 : O.le K.zero u) (hu : O.le u U)
  (ht : O.le (K.mul (K.mul (K.add (tw K) (K.neg ρ)) (K.add (tw K) (K.neg ρ))) (K.mul t t))
    (K.mul (K.mul u u) (ip K e1 e2 e3 (K.add (K.mul (tw K) a1) e1) (K.add (K.mul (tw K) a2) e2) (K.add (K.mul (tw K) a3) e3))))
  (T0 : O.le K.zero T) (k0 : O.le K.zero k) (κ0 : O.le K.zero κ) (hκ : O.le (K.mul u' u') (K.mul κ (K.mul U U))) (hU : K.mul (K.mul U U) (sq3 K a1 a2 a3) = K.one)

include hl l0 η0 th0 hθ hs s0 u0 hu ht T0 k0 κ0 hκ hU in
/-- **one mode with two polarisations, with the shortfall of the gain** -/
theorem two3 (h1 : O.le K.zero K.one) (α c z Q δ1 δ2 s1 s2 : R) (z0 : O.le K.zero z) (hc : O.le (K.add (K.mul α (K.mul U (K.mul U U))) (K.neg z)) (K.mul u' c))
    (g1 : K.mul (K.add K.one (tw K)) δ1 = K.mul c s1) (g2 : K.mul (K.add K.one (tw K)) δ2 = K.mul c s2)
    (sm : K.add s1 s2 = K.add (sq3 K e1 e2 e3) (K.neg (K.mul (K.mul U U) (ip K e1 e2 e3 a1 a2 a3)))) :
    O.le (K.add (K.add (K.add (K.neg (K.mul (K.add K.one (tw K)) (K.mul u' δ1))) (K.mul (Pc K u u' T k) (K.mul t t))) (K.mul Q (K.mul δ1 δ1)))
        (K.add (K.add (K.neg (K.mul (K.add K.one (tw K)) (K.mul u' δ2))) (K.mul (Pc K u u' T k) (K.mul t t))) (K.mul Q (K.mul δ2 δ2))))
      (K.add (K.neg (K.mul (K.mul U (K.mul (K.mul U U) (K.mul U U))) (nt K e1 e2 e3 α (K.mul (tw K) (K.mul (K.mul (fo K) T) (K.mul θ (K.add K.one η)))) a1 a2 a3)))
        (K.add (K.add (K.mul (tw K) (r1 K e1 e2 e3 η lam θ s U T k κ)) (K.mul Q (K.add (K.mul δ1 δ1) (K.mul δ2 δ2)))) (K.mul z (sq3 K e1 e2 e3)))) := by
  have t0 : O.le K.zero (tw K) := nn_add K O _ _ h1 h1
  have b := TwCost.cost K O e1 e2 e3 a1 a2 a3 η lam ρ θ s U u u' t T k κ hl l0 η0 th0 hθ hs s0 u0 hu ht T0 k0 κ0 hκ hU h1
  have m := short K O e1 e2 e3 a1 a2 a3 α (K.mul (tw K) (K.mul (K.mul (fo K) T) (K.mul θ (K.add K.one η)))) U (K.mul u' c) z
    (K.add (K.mul (tw K) (K.mul (Pc K u u' T k) (K.mul t t))) (K.mul Q (K.add (K.mul δ1 δ1) (K.mul δ2 δ2))))
    (K.add (K.mul (tw K) (r1 K e1 e2 e3 η lam θ s U T k κ)) (K.mul Q (K.add (K.mul δ1 δ1) (K.mul δ2 δ2)))) z0 hU hc (by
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

end TwSize
#print axioms TwSize.sqle
#print axioms TwSize.sq
#print axioms TwSize.up
#print axioms TwSize.low
#print axioms TwSize.inv2
#print axioms TwSize.jl
#print axioms TwSize.short
#print axioms TwSize.two3
