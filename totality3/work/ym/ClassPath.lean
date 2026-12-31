/-
  ym/ClassPath — T45, CL1-b3 (Band0, region of BandP, step 47m-11f): the classical path from δ to 0 for a quadratic action, by the Riccati recursion.
  T and M are symmetric biadditive forms (ym/FormSwap), T(x,x) ≥ 0, M(x,x) ≥ 0.  Sol: every form N with N(x,x) ≥ T(x,x) can be inverted against a form.
    lb_ad    sums of forms
    ric      **if G gives a form S(x,v) = T(x - G x, v) ≥ 0, symmetric, and N = S + T + 2 M, N(G' x, v) = T(x, v), then T(x - G' x, v) is such a form again**
    path     **for every n and δ there is h with h_0 = δ, h_(n+1) = 0 which solves the classical equation at all times**
  After the last time the path is continued by the equation itself.  Sol for finitely many coordinates follows from ym/PosSolve; this and the size of the last
  momentum are not shown here.  Lean 4 core only, no axioms.
-/
import ym.FormSwap
import ym.PosSolve

namespace ClassPath

open YMChain UVRec
open FormSwap (Bi El)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {X : Type} (ad : X → X → X) (ng : X → X) (sc : R → X → X) (ze : X)

/-- a symmetric form -/
structure Lb (B : X → X → R) : Prop where
  bi : Bi K ad ng B
  sr : ∀ c z x, B z (sc c x) = K.mul c (B z x)
  zr : ∀ z, B z ze = K.zero

variable {K ad ng sc ze}

theorem lb_ad {B B' : X → X → R} (b : Lb K ad ng sc ze B) (b' : Lb K ad ng sc ze B') : Lb K ad ng sc ze (fun x y => K.add (B x y) (B' x y)) where
  bi := {
    sy := fun x y => by rw [b.bi.sy, b'.bi.sy]
    ar := fun z x y => by
      rw [b.bi.ar, b'.bi.ar]
      lib_ring
    nr := fun z x => by
      rw [b.bi.nr, b'.bi.nr]
      lib_ring }
  sr := fun c z x => by
    rw [b.sr, b'.sr]
    lib_ring
  zr := fun z => by
    rw [b.zr, b'.zr]
    lib_ring

variable (K ad ng sc ze) (T M : X → X → R) (bT : Lb K ad ng sc ze T) (bM : Lb K ad ng sc ze M) (T0 : ∀ x, O.le K.zero (T x x)) (M0 : ∀ x, O.le K.zero (M x x))

/-- **the forms N ≥ T can be inverted** -/
def Sol : Prop := ∀ N B, Lb K ad ng sc ze N → Lb K ad ng sc ze B → (∀ x, O.le (T x x) (N x x)) → ∃ J : X → X, ∀ x v, N (J x) v = B x v

/-- what is left of T after the first step -/
def St (G : X → X) (x v : X) : R := K.add (T x v) (K.neg (T (G x) v))
/-- the form of the next step -/
def Nx (G : X → X) (x v : X) : R := K.add (St K T G x v) (K.add (T x v) (K.add (M x v) (M x v)))

/-- a good first step -/
def Gd (G : X → X) : Prop := Lb K ad ng sc ze (St K T G) ∧ ∀ x, O.le K.zero (St K T G x x)

include bT T0 M0 in
/-- **the Riccati recursion** -/
theorem ric (G G' : X → X) (g : Gd K O ad ng sc ze T G) (e : ∀ x v, Nx K T M G (G' x) v = T x v) (nN : Lb K ad ng sc ze (Nx K T M G)) : Gd K O ad ng sc ze T G' := by
  have s : ∀ x v, T (G' x) v = T (G' v) x := fun x v => by
    rw [bT.bi.sy (G' x) v, ← e v (G' x), nN.bi.sy, e x (G' v), bT.bi.sy]
  refine ⟨{ bi := { sy := fun x y => ?_, ar := fun z x y => ?_, nr := fun z x => ?_ }, sr := fun c z x => ?_, zr := fun z => ?_ }, fun x => ?_⟩
  · unfold St
    rw [bT.bi.sy x y, s x y]
  · unfold St
    rw [bT.bi.ar, bT.bi.ar]
    lib_ring
  · unfold St
    rw [bT.bi.nr, bT.bi.nr]
    lib_ring
  · unfold St
    rw [bT.sr, bT.sr]
    lib_ring
  · unfold St
    rw [bT.zr, bT.zr]
    lib_ring
  · have a := T0 (ad x (ng (G' x)))
    have b := g.2 (G' x)
    have c := M0 (G' x)
    have d := e x (G' x)
    refine of_cert K O _ _ _ (nn_add K O _ _ a (nn_add K O _ _ b (nn_add K O _ _ c c))) ?_
    rw [bT.bi.ar, bT.bi.al, bT.bi.al, bT.bi.nr, bT.bi.nl, bT.bi.nr, bT.bi.nl, bT.bi.sy x (G' x)]
    unfold St
    unfold Nx St at d
    rw [bT.bi.sy x (G' x)] at d
    generalize T (G' x) (G' x) = x1 at d ⊢
    generalize T (G (G' x)) (G' x) = x2 at d ⊢
    generalize M (G' x) (G' x) = x3 at d ⊢
    rw [← d]
    generalize T x x = x4
    lib_ring

/-- the path after the last time -/
def fr (F : X → X → X) (x y : X) : Nat → X
  | 0 => x
  | t + 1 => fr F y (F x y) t

/-- one more point at the beginning -/
def bf (x : X) (h : Nat → X) : Nat → X
  | 0 => x
  | t + 1 => h t

/-- the equation at the first time -/
def E3 (x y z : X) : Prop := ∀ v, K.add (K.add (T (ad y (ng z)) v) (K.neg (T (ad x (ng y)) v))) (FormSwap.tw K (M y v)) = K.zero

include bT in
theorem fr_el (A : X → X) (hA : ∀ x v, T (A x) v = M x v) : ∀ t x y,
    E3 K ad ng T M (fr (fun a b => ad (ad b (ad b (ng a))) (ad (A b) (A b))) x y t) (fr (fun a b => ad (ad b (ad b (ng a))) (ad (A b) (A b))) x y (t + 1))
      (fr (fun a b => ad (ad b (ad b (ng a))) (ad (A b) (A b))) x y (t + 2))
  | 0, x, y => fun v => by
    show K.add (K.add (T (ad y (ng (ad (ad y (ad y (ng x))) (ad (A y) (A y))))) v) (K.neg (T (ad x (ng y)) v))) (FormSwap.tw K (M y v)) = K.zero
    rw [bT.bi.al, bT.bi.nl, bT.bi.al, bT.bi.al, bT.bi.al, bT.bi.al, bT.bi.al, bT.bi.nl, bT.bi.nl, hA]
    unfold FormSwap.tw
    generalize T y v = x1
    generalize T x v = x2
    generalize M y v = x3
    lib_ring
  | t + 1, x, y => fr_el A hA t y _

include bT bM T0 M0 in
/-- **the classical path** -/
theorem path (H : Sol K O ad ng sc ze T) : ∀ n, ∃ G, Gd K O ad ng sc ze T G ∧ ∀ δ, ∃ h : Nat → X, h 0 = δ ∧ h 1 = G δ ∧ h (n + 1) = ze ∧ ∀ t, E3 K ad ng T M (h t) (h (t + 1)) (h (t + 2))
  | 0 => by
    obtain ⟨A, hA⟩ := H T M bT bM (fun x => O.le_refl _)
    have z : ∀ x v, St K T (fun _ => ze) x v = T x v := fun x v => by
      unfold St
      rw [bT.bi.sy ze v, bT.zr]
      lib_ring
    refine ⟨fun _ => ze, ⟨{ bi := { sy := fun x y => ?_, ar := fun z' x y => ?_, nr := fun z' x => ?_ }, sr := fun c z' x => ?_, zr := fun z' => ?_ }, fun x => ?_⟩,
      fun δ => ⟨fr (fun a b => ad (ad b (ad b (ng a))) (ad (A b) (A b))) δ ze, rfl, rfl, rfl, fun t => fr_el K ad ng sc ze T M bT A hA t δ ze⟩⟩
    · rw [z, z, bT.bi.sy]
    · rw [z, z, z, bT.bi.ar]
    · rw [z, z, bT.bi.nr]
    · rw [z, z, bT.sr]
    · rw [z, bT.zr]
    · rw [z]
      exact T0 x
  | n + 1 => by
    obtain ⟨G, g, hG⟩ := path H n
    have nN : Lb K ad ng sc ze (Nx K T M G) := lb_ad g.1 (lb_ad bT (lb_ad bM bM))
    obtain ⟨G', e⟩ := H (Nx K T M G) T nN bT (fun x => by
      refine of_cert K O _ _ _ (nn_add K O _ _ (g.2 x) (nn_add K O _ _ (M0 x) (M0 x))) ?_
      show K.add (K.add (St K T G x x) (K.add (T x x) (K.add (M x x) (M x x)))) (K.neg (T x x)) = _
      generalize St K T G x x = x1
      generalize T x x = x2
      generalize M x x = x3
      lib_ring)
    refine ⟨G', ric K O ad ng sc ze T M bT T0 M0 G G' g e nN, fun δ => ?_⟩
    obtain ⟨h, h0, h1, h2, h3⟩ := hG (G' δ)
    refine ⟨bf δ h, rfl, h0, h2, fun t => ?_⟩
    cases t with
    | zero =>
      show E3 K ad ng T M δ (h 0) (h 1)
      rw [h0, h1]
      intro v
      have d := e δ v
      unfold Nx St at d
      rw [bT.bi.al, bT.bi.al, bT.bi.nl, bT.bi.nl, ← d]
      unfold FormSwap.tw
      generalize T (G' δ) v = x1
      generalize T (G (G' δ)) v = x2
      generalize M (G' δ) v = x3
      lib_ring
    | succ t => exact h3 t

include bT bM T0 M0 in
/-- **the equation of ym/FormSwap** -/
theorem el (H : Sol K O ad ng sc ze T) (n : Nat) (δ : X) : ∃ h : Nat → X, h 0 = δ ∧ h (n + 1) = ze ∧ El K ad ng T M h := by
  obtain ⟨_, _, hG⟩ := path K O ad ng sc ze T M bT bM T0 M0 H n
  obtain ⟨h, h0, _, h2, h3⟩ := hG δ
  exact ⟨h, h0, h2, fun t v => h3 t v⟩

end ClassPath
#print axioms ClassPath.lb_ad
#print axioms ClassPath.ric
#print axioms ClassPath.fr_el
#print axioms ClassPath.path
#print axioms ClassPath.el
