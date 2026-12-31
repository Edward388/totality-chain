/-
  ym/MisBound — T45, CL1-b3 (Band0, region of BandP, step 47m-10z): the difference of the masses of two paths, bounded at good points.
  g_t is the classical solution of ym/QuadStart from δ to 0 in T = n + 1 steps, C ≥ 2.
    rev      **g_t = δ v u_(T-t)**
    g_ab     **so |g_t| ≤ D for t ≤ T if |δ| ≤ D**
    one      one mode: the first path has the mass μ1 before the shift and μ1' after it, the second μ2 and μ2'.  With |μi - μ| ≤ η, |μi' - μi| ≤ ζ,
             coordinates at most r and shifts at most D the change of the actions is at most that of ym/QuadSwap + kb, kb = 4 η D (2 r + D) + 4 ζ (r + D)²
    modes    **for a sum of N modes, with masses which depend on the two points of the step: the hypothesis of QuadStart.ie with k = Σ kb**
  In the box the masses depend on the holonomies.  By hand: η is of the order of the coupling times r, D is of the order of r, and r² is log β/β, so that kb is
  of the order β^(-1/2) up to logarithms and powers of the side.  The terms of the third order of the action are not treated here.
  Rational numbers for the bounds.  Lean 4 core only, no axioms.
-/
import ym.QuadStart

namespace MisBound

open YMChain UVRec GaussSum CellLoss
open QuadSwap (sb s ch)
open QuadStart (g g_s g_n g_T sq2 mis Cm)
open MomSize (u lin1)

section
variable {R : Type} (K : DetChain.CRing R) (C δ v : R) (n : Nat) (hv : K.mul v (u K C (n + 1)) = K.one)

include hv in
/-- **the solution read from the end** -/
theorem rev : ∀ s t, t + s = n + 1 → g K C δ v n t = K.mul δ (K.mul v (u K C s))
  | 0, t, e => by
    have e' : t = n + 1 := e
    rw [e', g_T K C δ v n hv]
    show K.zero = K.mul δ (K.mul v K.zero)
    lib_ring
  | 1, t, e => by
    have e' : t = n := Nat.succ.inj e
    rw [e', g_n K C δ v n hv]
    show K.mul δ v = K.mul δ (K.mul v K.one)
    lib_ring
  | s + 2, t, e => by
    have a := rev (s + 1) (t + 1) (by rw [← e]; lib_nat)
    have b := rev s (t + 2) (by rw [← e]; lib_nat)
    have c := g_s K C δ v n t
    rw [a, b] at c
    rw [MomSize.u_s]
    refine Eq.trans (b := K.add (K.mul C (K.mul δ (K.mul v (u K C (s + 1))))) (K.neg (sb K (K.mul C (K.mul δ (K.mul v (u K C (s + 1))))) (g K C δ v n t)))) ?_ ?_
    · generalize g K C δ v n t = x1
      generalize u K C (s + 1) = x2
      unfold sb
      lib_ring
    · rw [← c]
      generalize u K C (s + 1) = x2
      generalize u K C s = x3
      unfold sb
      lib_ring
end

section
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open RadMom (ab ab_add ab_le)
open TrunProd (ab_mul2 ab_self)

theorem mono (C : Q) (hC : ratO.le (ratR.add ratR.one ratR.one) C) (s : Nat) : ∀ d, ratO.le (u ratR C s) (u ratR C (s + d))
  | 0 => ratO.le_refl _
  | d + 1 => ratO.le_trans _ _ _ (mono C hC s d) (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (GaussPos.one_nn ratR ratO) (to_sub ratR ratO _ _ (lin1 ratR ratO C (GaussPos.one_nn ratR ratO) hC (s + d)).1)) (by
      show ratR.add (u ratR C (s + d + 1)) (ratR.neg (u ratR C (s + d))) = _
      generalize u ratR C (s + d + 1) = x1
      generalize u ratR C (s + d) = x2
      lib_ring))

/-- **the shifts are at most the first one** -/
theorem g_ab (C δ v D : Q) (n : Nat) (hC : ratO.le (ratR.add ratR.one ratR.one) C) (hv : ratR.mul v (u ratR C (n + 1)) = ratR.one) (v0 : ratO.le ratR.zero v) (hD : ab ratR ratO δ D)
    (t j : Nat) (e : n + 1 = t + j) : ab ratR ratO (g ratR C δ v n t) D := by
  rw [rev ratR C δ v n hv j t e.symm]
  have m := mono C hC j t
  rw [show j + t = n + 1 by rw [e]; lib_nat] at m
  have u0 := (lin1 ratR ratO C (GaussPos.one_nn ratR ratO) hC j).2
  have a : ratO.le (ratR.mul v (u ratR C j)) ratR.one := by
    rw [← hv]
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ v0 (to_sub ratR ratO _ _ m)) ?_
    generalize u ratR C (n + 1) = x1
    generalize u ratR C j = x2
    lib_ring
  have b := ab_mul2 δ (ratR.mul v (u ratR C j)) D (ratR.mul v (u ratR C j)) hD (ab_self _ (ratO.mul_nonneg _ _ v0 u0))
  refine ab_le ratR ratO _ _ _ b (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (RadMom.ab_nn ratR ratO _ _ hD) (to_sub ratR ratO _ _ a)) ?_)
  generalize ratR.mul v (u ratR C j) = x1
  lib_ring

theorem ab_ng (x b : Q) (h : ab ratR ratO x b) : ab ratR ratO (ratR.neg x) b := ⟨h.2, by
  rw [show ratR.neg (ratR.neg x) = x by lib_ring]
  exact h.1⟩

/-- the bound of the change of x² + y² -/
def sB (r D : Q) : Q := ratR.add (ratR.mul D (ratR.add (ratR.add r r) D)) (ratR.mul D (ratR.add (ratR.add r r) D))

theorem sq2_ab (a b x y r D : Q) (ha : ab ratR ratO a D) (hb : ab ratR ratO b D) (hx : ab ratR ratO x r) (hy : ab ratR ratO y r) : ab ratR ratO (sq2 ratR a b x y) (sB r D) :=
  ab_add ratR ratO _ _ _ _ (ab_mul2 _ _ _ _ ha (ab_add ratR ratO _ _ _ _ (ab_add ratR ratO _ _ _ _ hx hx) ha)) (ab_mul2 _ _ _ _ hb (ab_add ratR ratO _ _ _ _ (ab_add ratR ratO _ _ _ _ hy hy) hb))

/-- the sum of the squares of the shifted coordinates -/
def nB (r D : Q) : Q := ratR.add (ratR.mul (ratR.add r D) (ratR.add r D)) (ratR.mul (ratR.add r D) (ratR.add r D))

/-- the bound of what is left of one mode -/
def kb (η ζ r D : Q) : Q := ratR.add (ratR.add (ratR.mul η (sB r D)) (ratR.mul η (sB r D))) (ratR.add (ratR.mul ζ (nB r D)) (ratR.mul ζ (nB r D)))

/-- another mass -/
theorem s_mu (κ μ1 μ1' x y : Q) : s ratR κ μ1' x y = ratR.add (s ratR κ μ1 x y) (ratR.mul (sb ratR μ1' μ1) (ratR.add (ratR.mul x x) (ratR.mul y y))) := by
  unfold s sb
  lib_ring

/-- **one mode** -/
theorem one (κ μ μ1 μ1' μ2 μ2' η ζ r D : Q) (h : Nat → Q) (t : Nat) (x x' y y' : Q)
    (e1 : ab ratR ratO (sb ratR μ1 μ) η) (e2 : ab ratR ratO (sb ratR μ2 μ) η) (z1 : ab ratR ratO (sb ratR μ1' μ1) ζ) (z2 : ab ratR ratO (sb ratR μ2' μ2) ζ)
    (hh : ab ratR ratO (h t) D) (hh' : ab ratR ratO (h (t + 1)) D) (hx : ab ratR ratO x r) (hx' : ab ratR ratO x' r) (hy : ab ratR ratO y r) (hy' : ab ratR ratO y' r) :
    ratO.le (ratR.add (s ratR κ μ1' (ratR.add x (h t)) (ratR.add y (h (t + 1)))) (s ratR κ μ2' (sb ratR x' (h t)) (sb ratR y' (h (t + 1)))))
      (ratR.add (ratR.add (s ratR κ μ1 x y) (s ratR κ μ2 x' y')) (ratR.add (kb η ζ r D) (ch ratR κ μ h t x x' y y'))) := by
  have m := mis ratR κ μ h μ1 μ2 t x x' y y'
  have a1 := (ab_mul2 _ _ _ _ e1 (sq2_ab (h t) (h (t + 1)) x y r D hh hh' hx hy)).1
  have a2 := (ab_mul2 _ _ _ _ e2 (sq2_ab (ratR.neg (h t)) (ratR.neg (h (t + 1))) x' y' r D (ab_ng _ _ hh) (ab_ng _ _ hh') hx' hy')).1
  have b1 := ab_add ratR ratO _ _ _ _ hx hh
  have b2 := ab_add ratR ratO _ _ _ _ hy hh'
  have b3 := ab_add ratR ratO _ _ _ _ hx' (ab_ng _ _ hh)
  have b4 := ab_add ratR ratO _ _ _ _ hy' (ab_ng _ _ hh')
  have a3 := (ab_mul2 _ _ _ _ z1 (ab_add ratR ratO _ _ _ _ (ab_mul2 _ _ _ _ b1 b1) (ab_mul2 _ _ _ _ b2 b2))).1
  have a4 := (ab_mul2 _ _ _ _ z2 (ab_add ratR ratO _ _ _ _ (ab_mul2 _ _ _ _ b3 b3) (ab_mul2 _ _ _ _ b4 b4))).1
  rw [s_mu κ μ1 μ1', s_mu κ μ2 μ2']
  have m' : ratR.add (s ratR κ μ1 (ratR.add x (h t)) (ratR.add y (h (t + 1)))) (s ratR κ μ2 (sb ratR x' (h t)) (sb ratR y' (h (t + 1)))) =
      ratR.add (ratR.add (s ratR κ μ1 x y) (s ratR κ μ2 x' y')) (ratR.add (ch ratR κ μ h t x x' y y') (ratR.add (ratR.mul (sb ratR μ1 μ) (sq2 ratR (h t) (h (t + 1)) x y))
        (ratR.mul (sb ratR μ2 μ) (sq2 ratR (ratR.neg (h t)) (ratR.neg (h (t + 1))) x' y')))) := by
    rw [← m]
    generalize ratR.add (s ratR κ μ1 (ratR.add x (h t)) (ratR.add y (h (t + 1)))) (s ratR κ μ2 (sb ratR x' (h t)) (sb ratR y' (h (t + 1)))) = x1
    generalize ratR.add (s ratR κ μ1 x y) (s ratR κ μ2 x' y') = x2
    unfold sb
    lib_ring
  change ratO.le (ratR.mul (sb ratR μ2' μ2) (ratR.add (ratR.mul (sb ratR x' (h t)) (sb ratR x' (h t))) (ratR.mul (sb ratR y' (h (t + 1))) (sb ratR y' (h (t + 1)))))) (ratR.mul ζ (nB r D)) at a4
  change ratO.le _ (ratR.mul ζ (nB r D)) at a3
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a1) (to_sub ratR ratO _ _ a2)) (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a3) (to_sub ratR ratO _ _ a4))) ?_
  generalize s ratR κ μ1 (ratR.add x (h t)) (ratR.add y (h (t + 1))) = y1 at m' ⊢
  generalize s ratR κ μ2 (sb ratR x' (h t)) (sb ratR y' (h (t + 1))) = y2 at m' ⊢
  generalize ratR.mul (sb ratR μ1' μ1) (ratR.add (ratR.mul (ratR.add x (h t)) (ratR.add x (h t))) (ratR.mul (ratR.add y (h (t + 1))) (ratR.add y (h (t + 1))))) = y3
  generalize ratR.mul (sb ratR μ2' μ2) (ratR.add (ratR.mul (sb ratR x' (h t)) (sb ratR x' (h t))) (ratR.mul (sb ratR y' (h (t + 1))) (sb ratR y' (h (t + 1))))) = y4
  generalize ratR.mul (sb ratR μ1 μ) (sq2 ratR (h t) (h (t + 1)) x y) = y5 at m' ⊢
  generalize ratR.mul (sb ratR μ2 μ) (sq2 ratR (ratR.neg (h t)) (ratR.neg (h (t + 1))) x' y') = y6 at m' ⊢
  generalize ratR.add (s ratR κ μ1 x y) (s ratR κ μ2 x' y') = y7 at m' ⊢
  generalize ch ratR κ μ h t x x' y y' = y8 at m' ⊢
  rw [show ratR.add (ratR.add y1 y3) (ratR.add y2 y4) = ratR.add (ratR.add y1 y2) (ratR.add y3 y4) by lib_ring, m']
  unfold kb
  generalize ratR.mul η (sB r D) = z1
  generalize ratR.mul ζ (nB r D) = z2
  lib_ring

variable {A J : Type} (ms : List J) (κ μ : J → Q) (h : J → Nat → Q) (φ : J → A → Q) (m : J → A → A → Q) (η ζ r D : J → Q)

/-- the action of all modes, with masses which depend on the two points -/
def act (x y : A) : Q := sm ratR (fun i => s ratR (κ i) (m i x y) (φ i x) (φ i y)) ms

/-- **all modes** -/
theorem modes (α β : Nat → A → A) (G : A → Prop) (t : Nat) (ha : ∀ i s x, φ i (α s x) = ratR.add (φ i x) (h i s)) (hb : ∀ i s x, φ i (β s x) = sb ratR (φ i x) (h i s))
    (hφ : ∀ i x, G x → ab ratR ratO (φ i x) (r i)) (hh : ∀ i, ab ratR ratO (h i t) (D i) ∧ ab ratR ratO (h i (t + 1)) (D i))
    (x x' y y' : A) (gx : G x) (gx' : G x') (gy : G y) (gy' : G y') (e1 : ∀ i, ab ratR ratO (sb ratR (m i x y) (μ i)) (η i)) (e2 : ∀ i, ab ratR ratO (sb ratR (m i x' y') (μ i)) (η i))
    (z1 : ∀ i, ab ratR ratO (sb ratR (m i (α t x) (α (t + 1) y)) (m i x y)) (ζ i)) (z2 : ∀ i, ab ratR ratO (sb ratR (m i (β t x') (β (t + 1) y')) (m i x' y')) (ζ i)) :
    ratO.le (ratR.add (act ms κ φ m (α t x) (α (t + 1) y)) (act ms κ φ m (β t x') (β (t + 1) y')))
      (ratR.add (ratR.add (act ms κ φ m x y) (act ms κ φ m x' y')) (ratR.add (sm ratR (fun i => kb (η i) (ζ i) (r i) (D i)) ms) (Cm ms κ μ h φ t x x' y y'))) := by
  unfold act Cm
  rw [← sm_ad, ← sm_ad, ← sm_ad, ← sm_ad]
  refine sm_mo ratR ratO _ _ ms (fun i _ => ?_)
  show ratO.le (ratR.add (s ratR (κ i) (m i (α t x) (α (t + 1) y)) (φ i (α t x)) (φ i (α (t + 1) y))) (s ratR (κ i) (m i (β t x') (β (t + 1) y')) (φ i (β t x')) (φ i (β (t + 1) y')))) _
  rw [ha, ha, hb, hb]
  exact one (κ i) (μ i) _ _ _ _ (η i) (ζ i) (r i) (D i) (h i) t _ _ _ _ (e1 i) (e2 i) (z1 i) (z2 i) (hh i).1 (hh i).2 (hφ i x gx) (hφ i x' gx') (hφ i y gy) (hφ i y' gy')
end

end MisBound
#print axioms MisBound.rev
#print axioms MisBound.mono
#print axioms MisBound.g_ab
#print axioms MisBound.ab_ng
#print axioms MisBound.sq2_ab
#print axioms MisBound.s_mu
#print axioms MisBound.one
#print axioms MisBound.modes
