/-
  ym/QuadStart — T45, CL1-b3 (Band0, region of BandP, step 47m-10y): the exchange of the first points of two paths for a quadratic action and a remainder.
  One mode as in ym/QuadSwap: κ (x - y)² + μ (x² + y²), κ (C - 2) = 2 μ, u_t the solution of ym/MomSize with u_0 = 0, u_1 = 1.  With T = n + 1 and v u_T = 1
    g        the classical solution g_t = δ (v u_n u_t + u_(t+1) - C u_t)
    g_el, g_0, g_T   **it solves the equation, g_0 = δ and g_T = 0**
    g_p      **its momentum at the last time is 2 κ δ v**, by the constant determinant u_n² + (u_(n+1) - C u_n) u_(n+1) = 1
    starts   with X_0 + δ = X'_0 the whole change of the two actions is - (X_T - X'_T) 2 κ δ v
    mis      two paths with masses μ1, μ2 of their own: what is added to the change if g belongs to the mass μ
    ie       **for a sum of modes and a remainder: if the change of the action at good points is at most the change of the modes + k_t, then ExpSwap.Ie holds**,
             with f_t = F + the terms of ym/QuadSwap at the time t
  The bound k_t of the remainder for the box is OPEN.  Lean 4 core only, no axioms.
-/
import ym.StartSwap
import ym.ExpSwap
import ym.MomSize

namespace QuadStart

open YMChain UVRec GaussSum CellLoss
open QuadSwap (sb s p El ch bt Ch total step mom)
open MomSize (u)

section
variable {R : Type} (K : DetChain.CRing R) (κ μ C δ v : R) (n : Nat)

/-- the classical solution which ends in 0 -/
def g (t : Nat) : R := K.mul δ (K.add (K.mul (K.mul v (u K C n)) (u K C t)) (K.add (u K C (t + 1)) (K.neg (K.mul C (u K C t)))))

/-- the recursion -/
theorem g_s (t : Nat) : g K C δ v n (t + 2) = sb K (K.mul C (g K C δ v n (t + 1))) (g K C δ v n t) := by
  unfold g
  rw [MomSize.u_s K C (t + 1), MomSize.u_s K C t]
  generalize u K C (t + 1) = x1
  generalize u K C t = x2
  generalize u K C n = x3
  unfold sb
  lib_ring

/-- **the classical equation** -/
theorem g_el (hC : K.mul κ (sb K C (K.add K.one K.one)) = K.add μ μ) : El K κ μ (g K C δ v n) := fun t => by
  rw [g_s]
  generalize g K C δ v n (t + 1) = x1
  generalize g K C δ v n t = x2
  refine Eq.trans (b := K.mul x1 (K.add (K.add μ μ) (K.neg (K.mul κ (sb K C (K.add K.one K.one)))))) ?_ ?_
  · unfold sb
    lib_ring
  · rw [hC]
    lib_ring

theorem g_0 : g K C δ v n 0 = δ := by
  show K.mul δ (K.add (K.mul (K.mul v (u K C n)) K.zero) (K.add K.one (K.neg (K.mul C K.zero)))) = δ
  generalize u K C n = x3
  lib_ring

theorem g_T (hv : K.mul v (u K C (n + 1)) = K.one) : g K C δ v n (n + 1) = K.zero := by
  unfold g
  rw [MomSize.u_s K C n]
  refine Eq.trans (b := K.mul δ (K.add (K.mul (K.mul v (u K C (n + 1))) (u K C n)) (K.neg (u K C n)))) ?_ ?_
  · generalize u K C (n + 1) = x1
    generalize u K C n = x2
    unfold sb
    lib_ring
  · rw [hv]
    generalize u K C n = x2
    lib_ring

/-- **the constant determinant** -/
theorem det : ∀ n, K.add (K.mul (u K C n) (u K C n)) (K.mul (K.add (u K C (n + 1)) (K.neg (K.mul C (u K C n)))) (u K C (n + 1))) = K.one
  | 0 => by
    show K.add (K.mul K.zero K.zero) (K.mul (K.add K.one (K.neg (K.mul C K.zero))) K.one) = K.one
    lib_ring
  | n + 1 => by
    refine Eq.trans ?_ (det n)
    rw [MomSize.u_s K C n]
    generalize u K C (n + 1) = x1
    generalize u K C n = x2
    unfold sb
    lib_ring

/-- one step before the end -/
theorem g_n (hv : K.mul v (u K C (n + 1)) = K.one) : g K C δ v n n = K.mul δ v := by
  have d := det K C n
  unfold g
  refine Eq.trans (b := K.mul δ (K.add (K.mul (K.mul v (u K C n)) (u K C n)) (K.mul (K.mul v (u K C (n + 1))) (K.add (u K C (n + 1)) (K.neg (K.mul C (u K C n))))))) ?_ ?_
  · rw [hv]
    generalize u K C (n + 1) = x1
    generalize u K C n = x2
    lib_ring
  · refine Eq.trans (b := K.mul (K.mul δ v) (K.add (K.mul (u K C n) (u K C n)) (K.mul (K.add (u K C (n + 1)) (K.neg (K.mul C (u K C n)))) (u K C (n + 1))))) ?_ ?_
    · generalize u K C (n + 1) = x1
      generalize u K C n = x2
      lib_ring
    · rw [d]
      lib_ring

/-- **the momentum at the last time** -/
theorem g_p (hC : K.mul κ (sb K C (K.add K.one K.one)) = K.add μ μ) (hv : K.mul v (u K C (n + 1)) = K.one) :
    p K κ μ (g K C δ v n) (n + 1) = K.add (K.mul κ (K.mul δ v)) (K.mul κ (K.mul δ v)) := by
  rw [mom K κ μ _ (g_el K κ μ C δ v n hC) n, g_T K C δ v n hv, g_n K C δ v n hv]
  unfold sb
  lib_ring

/-- **the first points exchanged** -/
theorem starts (hC : K.mul κ (sb K C (K.add K.one K.one)) = K.add μ μ) (hv : K.mul v (u K C (n + 1)) = K.one) (X X' : Nat → R) (h0 : K.add (X 0) δ = X' 0) :
    Ch K κ μ (g K C δ v n) X X' n = K.neg (K.mul (sb K (X (n + 1)) (X' (n + 1))) (K.add (K.mul κ (K.mul δ v)) (K.mul κ (K.mul δ v)))) := by
  rw [total K κ μ _ (g_el K κ μ C δ v n hC) X X' n]
  unfold bt
  rw [g_p K κ μ C δ v n hC hv, g_T K C δ v n hv, g_0, ← h0]
  generalize p K κ μ (g K C δ v n) 0 = x1
  generalize X (n + 1) = x3
  generalize X' (n + 1) = x4
  generalize X 0 = x5
  unfold sb
  lib_ring

/-- the change of x² + y² under a shift -/
def sq2 (a b x y : R) : R := K.add (K.mul a (K.add (K.add x x) a)) (K.mul b (K.add (K.add y y) b))

/-- **masses of their own** -/
theorem mis (h : Nat → R) (μ1 μ2 : R) (t : Nat) (x x' y y' : R) :
    sb K (K.add (s K κ μ1 (K.add x (h t)) (K.add y (h (t + 1)))) (s K κ μ2 (sb K x' (h t)) (sb K y' (h (t + 1))))) (K.add (s K κ μ1 x y) (s K κ μ2 x' y')) =
      K.add (ch K κ μ h t x x' y y') (K.add (K.mul (sb K μ1 μ) (sq2 K (h t) (h (t + 1)) x y)) (K.mul (sb K μ2 μ) (sq2 K (K.neg (h t)) (K.neg (h (t + 1))) x' y'))) := by
  unfold ch s sq2 sb
  generalize h t = x1
  generalize h (t + 1) = x2
  lib_ring
end

section
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing

variable {A J : Type} (ms : List J) (κ μ : J → Q) (h : J → Nat → Q) (φ : J → A → Q) (b : A → A → Q) (M F : Q) (k : Nat → Q) (α β : Nat → A → A) (G : A → Prop)

/-- the terms of all modes at the time t -/
def Bt (t : Nat) (x x' : A) : Q := sm ratR (fun i => bt ratR (κ i) (μ i) (h i) t (φ i x) (φ i x')) ms
/-- the change of all modes in a step -/
def Cm (t : Nat) (x x' y y' : A) : Q := sm ratR (fun i => ch ratR (κ i) (μ i) (h i) t (φ i x) (φ i x') (φ i y) (φ i y')) ms

theorem cm_bt (hE : ∀ i, El ratR (κ i) (μ i) (h i)) (t : Nat) (x x' y y' : A) :
    ratR.add (Cm ms κ μ h φ t x x' y y') (Bt ms κ μ h φ (t + 1) y y') = Bt ms κ μ h φ t x x' := by
  unfold Cm Bt
  rw [← sm_ad]
  refine sm_cg ratR _ _ (fun i => ?_) ms
  rw [step ratR (κ i) (μ i) (h i) (hE i) t]
  generalize bt ratR (κ i) (μ i) (h i) t (φ i x) (φ i x') = x1
  generalize bt ratR (κ i) (μ i) (h i) (t + 1) (φ i y) (φ i y') = x2
  unfold sb
  lib_ring

/-- **the inequality of the exponents from the modes and a remainder** -/
theorem ie (hE : ∀ i, El ratR (κ i) (μ i) (h i))
    (H : ∀ t x x' y y', G x → G x' → G y → G y' → ratO.le (ratR.add (b (α t x) (α (t + 1) y)) (b (β t x') (β (t + 1) y')))
      (ratR.add (ratR.add (b x y) (b x' y')) (ratR.add (k t) (Cm ms κ μ h φ t x x' y y')))) :
    ExpSwap.Ie (fun x y => ratR.add M (ratR.neg (b x y))) (fun t x x' => ratR.add F (Bt ms κ μ h φ t x x')) k α β G := fun t x x' y y' g1 g2 g3 g4 => by
  have q := H t x x' y y' g1 g2 g3 g4
  refine of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ q) ?_
  show ratR.add (ratR.add (k t) (ratR.add (ratR.add F (Bt ms κ μ h φ t x x'))
      (ratR.add (ratR.add M (ratR.neg (b (α t x) (α (t + 1) y)))) (ratR.add M (ratR.neg (b (β t x') (β (t + 1) y')))))))
    (ratR.neg (ratR.add (ratR.add (ratR.add M (ratR.neg (b x y))) (ratR.add M (ratR.neg (b x' y')))) (ratR.add F (Bt ms κ μ h φ (t + 1) y y')))) = _
  rw [← cm_bt ms κ μ h φ hE t x x' y y']
  generalize Bt ms κ μ h φ (t + 1) y y' = x1
  generalize Cm ms κ μ h φ t x x' y y' = x2
  generalize b (α t x) (α (t + 1) y) = x3
  generalize b (β t x') (β (t + 1) y') = x4
  lib_ring

/-- at the first time nothing is left if the first points are exchanged -/
theorem bt_0 (x x' : A) (e : ∀ i, ratR.add (φ i x) (h i 0) = φ i x') : Bt ms κ μ h φ 0 x x' = ratR.zero := by
  refine (sm_cg ratR _ (fun _ => ratR.zero) (fun i => ?_) ms).trans ?_
  · unfold bt
    rw [← e i]
    generalize p ratR (κ i) (μ i) (h i) 0 = x1
    unfold sb
    lib_ring
  · induction ms with
    | nil => rfl
    | cons a l ih =>
      show ratR.add ratR.zero (sm ratR (fun _ => ratR.zero) l) = ratR.zero
      rw [ih]
      lib_ring
end

end QuadStart
#print axioms QuadStart.g_s
#print axioms QuadStart.g_el
#print axioms QuadStart.g_0
#print axioms QuadStart.g_T
#print axioms QuadStart.det
#print axioms QuadStart.g_n
#print axioms QuadStart.g_p
#print axioms QuadStart.starts
#print axioms QuadStart.mis
#print axioms QuadStart.cm_bt
#print axioms QuadStart.ie
#print axioms QuadStart.bt_0
