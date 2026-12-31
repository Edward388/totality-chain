/-
  ym/CurvLap — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l14z2): the covariant Laplacian of the curvature of a configuration.
  Fields have values in the vectors.  (U_i f)(x) = R(u_i(x)) f(σ_i x) with inverse R_i, d_i = U_i − 1, d_i' = R_i − 1, and w_ij is the imaginary part of the plaquette at x in the directions i, j.
    one      d_k' d_k w_ij = d_k' z_kij + d_i d_k' w_kj − d_j d_k' w_ki + [d_k', d_i] w_kj − [d_k', d_j] w_ki, z_kij = d_k w_ij − d_i w_kj + d_j w_ki, for all fields w
    lap      **summed over the directions k:  Σ_k d_k' d_k w_ij = d_i g_j − d_j g_i + Σ_k (d_k' z_kij + commutators), g_j = Σ_k d_k' w_kj**
    com_b    **the commutator [d_k', d_i] f at x is at most e |f| at one site, 4 |Im P|² ≤ e² for the plaquette P in the directions k, i**
    z_b      **z_kij is at most Σ t t' over the pairs of the six plaquettes of the cube** (ym/CubeBian)
  g_j is the gradient of the action at the link j up to the factor.  So the Laplacian of the curvature is a derivative of the gradient plus terms of the second order in the curvature, for every
  configuration.  The sum of these terms over the scales is not treated here.  DefClos.FamB, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CubeBian
import ym.DiaDif

namespace CurvLap

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec TwistGap SheetSum CurlVar
open CurlOp (rv)
open OpHodge (t2)
open CubeBian (pq dc s2 m1 bian)
open RectStokes (qm_assoc qc_qm qn_qc)

section
variable {S : Type}

/-- sum and difference of fields -/
def fa (f g : S → V3 Q) (x : S) : V3 Q := ad ratR (f x) (g x)
def fs (f g : S → V3 Q) (x : S) : V3 Q := ad ratR (f x) (ng ratR (g x))
def f0 (_ : S) : V3 Q := ⟨ratR.zero, ratR.zero, ratR.zero⟩

/-- linear operators on the fields -/
structure Ln (T : (S → V3 Q) → S → V3 Q) : Prop where
  cg : ∀ f g, (∀ x, f x = g x) → ∀ x, T f x = T g x
  a : ∀ f g x, T (fa f g) x = ad ratR (T f x) (T g x)
  n : ∀ f x, T (fun y => ng ratR (f y)) x = ng ratR (T f x)

/-- T − 1 -/
def dd (T : (S → V3 Q) → S → V3 Q) (f : S → V3 Q) (x : S) : V3 Q := ad ratR (T f x) (ng ratR (f x))

theorem dd_l (T : (S → V3 Q) → S → V3 Q) (h : Ln T) : Ln (dd T) where
  cg := fun f g e x => by
    unfold dd
    rw [h.cg f g e, e]
  a := fun f g x => by
    show ad ratR (T (fa f g) x) (ng ratR (ad ratR (f x) (g x))) = ad ratR (ad ratR (T f x) (ng ratR (f x))) (ad ratR (T g x) (ng ratR (g x)))
    rw [h.a]
    apply v3_ext <;>
    · dsimp only [ad, ng]
      lib_ring
  n := fun f x => by
    show ad ratR (T (fun y => ng ratR (f y)) x) (ng ratR (ng ratR (f x))) = ng ratR (ad ratR (T f x) (ng ratR (f x)))
    rw [h.n]
    apply v3_ext <;>
    · dsimp only [ad, ng]
      lib_ring

theorem l_s (T : (S → V3 Q) → S → V3 Q) (h : Ln T) (f g : S → V3 Q) (x : S) : T (fs f g) x = ad ratR (T f x) (ng ratR (T g x)) := by
  rw [← h.n]
  exact h.a f (fun y => ng ratR (g y)) x

theorem l_0 (T : (S → V3 Q) → S → V3 Q) (h : Ln T) (x : S) : T f0 x = f0 x := by
  have a := l_s T h f0 f0 x
  have e : ∀ v : V3 Q, ad ratR v (ng ratR v) = ⟨ratR.zero, ratR.zero, ratR.zero⟩ := fun v => by
    cases v with | mk a b c =>
    apply v3_ext <;> exact ratR.add_neg _
  rw [e, h.cg (fs f0 f0) f0 (fun y => e _)] at a
  exact a

variable (V V' : (S → V3 Q) → S → V3 Q)

/-- the commutator of V' and V -/
def cm (f : S → V3 Q) (x : S) : V3 Q := ad ratR (dd V' (dd V f) x) (ng ratR (dd V (dd V' f) x))

theorem cm_e (h : Ln V) (h' : Ln V') (f : S → V3 Q) (x : S) : cm V V' f x = ad ratR (V' (V f) x) (ng ratR (V (V' f) x)) := by
  unfold cm
  have a : dd V' (dd V f) x = ad ratR (ad ratR (V' (V f) x) (ng ratR (V' f x))) (ng ratR (ad ratR (V f x) (ng ratR (f x)))) := by
    show ad ratR (V' (fs (V f) f) x) _ = _
    rw [l_s V' h']
    rfl
  have b : dd V (dd V' f) x = ad ratR (ad ratR (V (V' f) x) (ng ratR (V f x))) (ng ratR (ad ratR (V' f x) (ng ratR (f x)))) := by
    show ad ratR (V (fs (V' f) f) x) _ = _
    rw [l_s V h]
    rfl
  rw [a, b]
  apply v3_ext <;>
  · dsimp only [ad, ng]
    lib_ring

/-- the exterior derivative -/
def zz (Uk Ui Uj : (S → V3 Q) → S → V3 Q) (wij wkj wki : S → V3 Q) (x : S) : V3 Q :=
  ad ratR (ad ratR (dd Uk wij x) (ng ratR (dd Ui wkj x))) (dd Uj wki x)

/-- **one direction** -/
theorem one (Uk Uk' Ui Uj : (S → V3 Q) → S → V3 Q) (hk : Ln Uk') (wij wkj wki : S → V3 Q) (x : S) :
    dd Uk' (dd Uk wij) x = ad ratR (ad ratR (dd Uk' (zz Uk Ui Uj wij wkj wki) x) (ad ratR (dd Ui (dd Uk' wkj) x) (ng ratR (dd Uj (dd Uk' wki) x))))
      (ad ratR (cm Ui Uk' wkj x) (ng ratR (cm Uj Uk' wki x))) := by
  have H := dd_l Uk' hk
  have a : dd Uk' (zz Uk Ui Uj wij wkj wki) x = ad ratR (ad ratR (dd Uk' (dd Uk wij) x) (ng ratR (dd Uk' (dd Ui wkj) x))) (dd Uk' (dd Uj wki) x) := by
    show dd Uk' (fa (fs (dd Uk wij) (dd Ui wkj)) (dd Uj wki)) x = _
    rw [H.a, l_s _ H]
  rw [a]
  unfold cm
  apply v3_ext <;>
  · dsimp only [ad, ng]
    lib_ring

/-! ## the sum over the directions -/

variable {D : Type}

/-- sums of fields -/
def fsm (F : D → S → V3 Q) : List D → S → V3 Q
  | [] => f0
  | k :: l => fa (F k) (fsm F l)

theorem l_sm (T : (S → V3 Q) → S → V3 Q) (h : Ln T) (F : D → S → V3 Q) (x : S) : ∀ l, T (fsm F l) x = fsm (fun k => T (F k)) l x
  | [] => l_0 T h x
  | k :: l => by
    show T (fa (F k) (fsm F l)) x = ad ratR (T (F k) x) (fsm (fun k => T (F k)) l x)
    rw [h.a, l_sm T h F x l]

variable (U U' : D → (S → V3 Q) → S → V3 Q) (hU : ∀ k, Ln (U k)) (hU' : ∀ k, Ln (U' k)) (w : D → D → S → V3 Q)

/-- the divergence of the curvature -/
def gd (l : List D) (j : D) : S → V3 Q := fsm (fun k => dd (U' k) (w k j)) l
/-- the terms of the second order -/
def qd (i j k : D) (x : S) : V3 Q := ad ratR (dd (U' k) (zz (U k) (U i) (U j) (w i j) (w k j) (w k i)) x) (ad ratR (cm (U i) (U' k) (w k j) x) (ng ratR (cm (U j) (U' k) (w k i) x)))

include hU hU' in
/-- **the Laplacian of the curvature** -/
theorem lap (i j : D) (x : S) : ∀ l, fsm (fun k => dd (U' k) (dd (U k) (w i j))) l x =
    ad ratR (ad ratR (dd (U i) (gd U' w l j) x) (ng ratR (dd (U j) (gd U' w l i) x))) (fsm (qd U U' w i j) l x)
  | [] => by
    show f0 x = ad ratR (ad ratR (dd (U i) f0 x) (ng ratR (dd (U j) f0 x))) (f0 x)
    rw [l_0 _ (dd_l _ (hU i)), l_0 _ (dd_l _ (hU j))]
    apply v3_ext <;>
    · dsimp only [ad, ng, f0]
      lib_ring
  | k :: l => by
    show ad ratR (dd (U' k) (dd (U k) (w i j)) x) (fsm (fun k => dd (U' k) (dd (U k) (w i j))) l x) =
      ad ratR (ad ratR (dd (U i) (fa (dd (U' k) (w k j)) (gd U' w l j)) x) (ng ratR (dd (U j) (fa (dd (U' k) (w k i)) (gd U' w l i)) x))) (ad ratR (qd U U' w i j k x) (fsm (qd U U' w i j) l x))
    rw [lap i j x l, one (U k) (U' k) (U i) (U j) (hU' k) (w i j) (w k j) (w k i) x, (dd_l _ (hU i)).a, (dd_l _ (hU j)).a]
    unfold qd
    generalize fsm (fun k x => ad ratR (dd (U' k) (zz (U k) (U i) (U j) (w i j) (w k j) (w k i)) x) (ad ratR (cm (U i) (U' k) (w k j) x) (ng ratR (cm (U j) (U' k) (w k i) x)))) l x = y
    apply v3_ext <;>
    · dsimp only [ad, ng]
      lib_ring
end

/-! ## the configuration -/

section
variable {S D : Type} (u : D → S → H4 Q) (σ τ : D → S → S) (hu : ∀ i x, qn ratR (u i x) = ratR.one)
  (st : ∀ i x, σ i (τ i x) = x) (ts : ∀ i x, τ i (σ i x) = x) (sc' : ∀ i j x, σ i (σ j x) = σ j (σ i x))

/-- the covariant shifts -/
def Us (i : D) (f : S → V3 Q) (x : S) : V3 Q := rv (u i x) (f (σ i x))
def Ur (i : D) (f : S → V3 Q) (x : S) : V3 Q := rv (qc ratR (u i (τ i x))) (f (τ i x))
/-- the plaquette and its imaginary part -/
def pl (i j : D) (x : S) : H4 Q := pq (u i x) (u j (σ i x)) (u i (σ j x)) (u j x)
def cw (i j : D) (x : S) : V3 Q := (pl u σ i j x).v

theorem us_l (i : D) : Ln (Us u σ i) where
  cg := fun f g e x => congrArg (rv (u i x)) (e _)
  a := fun f g x => rv_ad _ _ _
  n := fun f x => rv_ng _ _
theorem ur_l (i : D) : Ln (Ur u τ i) where
  cg := fun f g e x => congrArg (rv (qc ratR (u i (τ i x)))) (e _)
  a := fun f g x => rv_ad _ _ _
  n := fun f x => rv_ng _ _

/-- the length of the imaginary part does not change under a conjugation -/
theorem im_c (a p : H4 Q) (ha : qn ratR a = ratR.one) : nr ratR (qm ratR (qm ratR a p) (qc ratR a)).v = nr ratR p.v := by
  have e : (qm ratR (qm ratR a p) (qc ratR a)).v = rv a p.v := CubeBian.ca_v a p
  rw [e, CurlOp.rv_n, ha]
  generalize nr ratR p.v = x
  lib_ring

include hu st ts sc' in
/-- **the commutator** -/
theorem com_b (k i : D) (f : S → V3 Q) (x : S) (e : Q) (he : ratO.le (ratR.mul (ratR.mul t2 t2) (nr ratR (cw u σ k i (τ k x)))) (ratR.mul e e)) :
    ratO.le (nr ratR (cm (Us u σ i) (Ur u τ k) f x)) (ratR.mul (ratR.mul e e) (nr ratR (f (σ i (τ k x))))) := by
  rw [cm_e _ _ (us_l u σ i) (ur_l u τ k)]
  have ex : τ k (σ i x) = σ i (τ k x) := by
    have a : σ i x = σ k (σ i (τ k x)) := by rw [sc' k i, st]
    rw [a, ts]
  show ratO.le (nr ratR (ad ratR (rv (qc ratR (u k (τ k x))) (rv (u i (τ k x)) (f (σ i (τ k x))))) (ng ratR (rv (u i x) (rv (qc ratR (u k (τ k (σ i x)))) (f (τ k (σ i x)))))))) _
  rw [ex, ← rv_mul, ← rv_mul]
  have xy : x = σ k (τ k x) := (st k x).symm
  generalize hy : τ k x = y at *
  have ux : u i x = u i (σ k y) := congrArg (u i) xy
  rw [ux]
  refine DiaDif.rot _ _ ?_ ?_ e ?_ _
  · rw [SheetSum.qn_mul, qn_qc, hu, hu]
    exact ratR.one_mul _
  · rw [SheetSum.qn_mul, qn_qc, hu, hu]
    exact ratR.one_mul _
  · have c : qm ratR (qc ratR (qm ratR (u i (σ k y)) (qc ratR (u k (σ i y))))) (qm ratR (qc ratR (u k y)) (u i y)) =
        qm ratR (qm ratR (qc ratR (u i y)) (qc ratR (pl u σ k i y))) (qc ratR (qc ratR (u i y))) := by
      unfold pl pq
      repeat rw [qc_qm]
      repeat rw [TwoBg.qcc]
      repeat rw [qm_assoc]
      rw [CubeBian.can _ _ (hu i y)]
    rw [c, im_c _ _ ((qn_qc ratR _).trans (hu i y))]
    have n : nr ratR (qc ratR (pl u σ k i y)).v = nr ratR (cw u σ k i y) := by
      show nr ratR (ng ratR (pl u σ k i y).v) = nr ratR (pl u σ k i y).v
      generalize (pl u σ k i y).v = v
      cases v with | mk a b c =>
      dsimp only [nr, dot, ng]
      lib_ring
    rw [n]
    exact he

/-- the list of six bounds -/
def six (t1 t2 t3 t4 t5 t6 : Q) : Q := s2 [(qo ratR, t1), (qo ratR, t2), (qo ratR, t3), (qo ratR, t4), (qo ratR, t5), (qo ratR, t6)]

include hu sc' in
/-- **the exterior derivative of the curvature** -/
theorem z_b (k i j : D) (x : S) (t : D → D → S → Q) (t0 : ∀ i j x, ratO.le ratR.zero (t i j x)) (ht : ∀ i j x, ratO.le (qn ratR (m1 (pl u σ i j x))) (ratR.mul (t i j x) (t i j x))) :
    ratO.le (nr ratR (zz (Us u σ k) (Us u σ i) (Us u σ j) (cw u σ i j) (cw u σ k j) (cw u σ k i) x))
      (ratR.mul (six (t k i x) (t k j (σ i x)) (t i j x) (t k i (σ j x)) (t k j x) (t i j (σ k x))) (six (t k i x) (t k j (σ i x)) (t i j x) (t k i (σ j x)) (t k j x) (t i j (σ k x)))) := by
  have c1 : σ i (σ k x) = σ k (σ i x) := sc' i k x
  have c2 : σ j (σ k x) = σ k (σ j x) := sc' j k x
  have c3 : σ j (σ i x) = σ i (σ j x) := sc' j i x
  have h2 := ht k j (σ i x)
  have h4 := ht k i (σ j x)
  have h6 := ht i j (σ k x)
  unfold pl at h2 h4 h6
  rw [c3] at h2
  rw [c1, c2] at h6
  have b := bian (u k x) (u k (σ i x)) (u k (σ j x)) (u k (σ i (σ j x))) (u i x) (u i (σ k x)) (u i (σ j x)) (u i (σ k (σ j x))) (u j x) (u j (σ k x)) (u j (σ i x)) (u j (σ k (σ i x)))
    (hu _ _) (hu _ _) (hu _ _) (hu _ _) (hu _ _) (hu _ _) (hu _ _) (hu _ _) (hu _ _) (hu _ _) (hu _ _) (hu _ _)
    (t k i x) (t k j (σ i x)) (t i j x) (t k i (σ j x)) (t k j x) (t i j (σ k x)) (t0 _ _ _) (t0 _ _ _) (t0 _ _ _) (t0 _ _ _) (t0 _ _ _) (t0 _ _ _)
    (ht k i x) h2 (ht i j x) h4 (ht k j x) h6
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) b
  show nr ratR (ad ratR (ad ratR (dc (u k x) (pl u σ i j (σ k x)) (pl u σ i j x)) (ng ratR (dc (u i x) (pl u σ k j (σ i x)) (pl u σ k j x)))) (dc (u j x) (pl u σ k i (σ j x)) (pl u σ k i x))) = _
  unfold pl
  rw [c1, c2, c3]
end

end CurvLap
#print axioms CurvLap.dd_l
#print axioms CurvLap.l_s
#print axioms CurvLap.l_0
#print axioms CurvLap.cm_e
#print axioms CurvLap.one
#print axioms CurvLap.l_sm
#print axioms CurvLap.lap
#print axioms CurvLap.us_l
#print axioms CurvLap.ur_l
#print axioms CurvLap.im_c
#print axioms CurvLap.com_b
#print axioms CurvLap.z_b
