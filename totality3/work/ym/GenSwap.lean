/-
  ym/GenSwap — T45, CL1-b3 (Band0, region of BandP, step 47m-11k): the exchange and the classical path for an arbitrary quadratic step
  q(x, y) = A(x, x) + 2 C(x, y) + D(y, y), where A, D are symmetric and C is biadditive, not symmetric.
  In ym/TimePts the time links are a part of the points, so the step is not of the form T(x − y, x − y) + M(x, x) + M(y, y) of ym/FormSwap.
  A path h solves the classical equation at t + 1 if D(h_(t+1), v) + C(h_t, v) + A(h_(t+1), v) + C(v, h_(t+2)) = 0 for all v.
    step     **q(x + h_t, y + h_(t+1)) + q(x' − h_t, y' − h_(t+1)) − q(x, y) − q(x', y') = P_t(x − x' + h_t) − P_(t+1)(y − y' + h_(t+1))**, exactly
    ric      the Riccati recursion: S'(x, v) = A(x, v) + C(v, G' x) with (D + S)(G' x, v) = −C(x, v); S' is symmetric, and ≥ 0 if q ≥ 0
    dfn      D + S is definite if q(x, y) = 0 and D(x, x) = 0 only for x = 0: no form has to be definite alone
    path     **for every n and δ there is h with h_0 = δ and h_t = 0 for t > n which solves the equation at the times 1, …, n**
  Sl, that definite forms can be inverted against biadditive forms, holds for finitely many coordinates (ym/PosSolve); this is not shown here.
  Lean 4 core only, no axioms.
-/
import ym.VecSol

namespace GenSwap

open YMChain UVRec
open FormSwap (Bi tw)
open ClassPath (Lb lb_ad bf)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {X : Type} (ad : X → X → X) (ng : X → X) (sc : R → X → X) (ze : X)

/-- biadditive -/
structure Bl (C : X → X → R) : Prop where
  al : ∀ x y z, C (ad x y) z = K.add (C x z) (C y z)
  ar : ∀ z x y, C z (ad x y) = K.add (C z x) (C z y)
  nl : ∀ x z, C (ng x) z = K.neg (C x z)
  nr : ∀ z x, C z (ng x) = K.neg (C z x)
  sl : ∀ c x z, C (sc c x) z = K.mul c (C x z)
  sr : ∀ c z x, C z (sc c x) = K.mul c (C z x)
  zl : ∀ z, C ze z = K.zero
  zr : ∀ z, C z ze = K.zero

variable (A C D : X → X → R)

/-- the step -/
def q (x y : X) : R := K.add (K.add (A x x) (tw K (C x y))) (D y y)
/-- the momentum -/
def P (h : Nat → X) (t : Nat) (v : X) : R := tw K (K.add (A (h t) v) (C v (h (t + 1))))
/-- the classical equation at three points -/
def E3 (x y z : X) : Prop := ∀ v, K.add (K.add (D y v) (C x v)) (K.add (A y v) (C v z)) = K.zero

variable {K ad ng sc ze A C D} (bA : Lb K ad ng sc ze A) (bD : Lb K ad ng sc ze D) (bC : Bl K ad ng sc ze C)

include bA bD bC in
/-- **one step** -/
theorem step (h : Nat → X) (t : Nat) (E : E3 K A C D (h t) (h (t + 1)) (h (t + 2))) (x x' y y' : X) :
    K.add (K.add (q K A C D (ad x (h t)) (ad y (h (t + 1)))) (q K A C D (ad x' (ng (h t))) (ad y' (ng (h (t + 1)))))) (P K A C h (t + 1) (ad (ad y (ng y')) (h (t + 1)))) =
      K.add (K.add (q K A C D x y) (q K A C D x' y')) (P K A C h t (ad (ad x (ng x')) (h t))) := by
  have e := E (ad (ad y (ng y')) (h (t + 1)))
  unfold P q
  show K.add _ (tw K (K.add (A (h (t + 1)) (ad (ad y (ng y')) (h (t + 1)))) (C (ad (ad y (ng y')) (h (t + 1))) (h (t + 2))))) = _
  generalize h (t + 2) = z at e ⊢
  generalize h (t + 1) = k at e ⊢
  generalize h t = i at e ⊢
  have e' : K.add (A k (ad (ad y (ng y')) k)) (C (ad (ad y (ng y')) k) z) = K.neg (K.add (D k (ad (ad y (ng y')) k)) (C i (ad (ad y (ng y')) k))) := by
    refine Eq.trans (b := K.add (K.add (K.add (D k (ad (ad y (ng y')) k)) (C i (ad (ad y (ng y')) k))) (K.add (A k (ad (ad y (ng y')) k)) (C (ad (ad y (ng y')) k) z)))
      (K.neg (K.add (D k (ad (ad y (ng y')) k)) (C i (ad (ad y (ng y')) k))))) (by lib_ring) ?_
    rw [e]
    lib_ring
  rw [e']
  simp only [bA.bi.ar, bA.bi.nr, bA.bi.al, bA.bi.nl, bD.bi.ar, bD.bi.nr, bD.bi.al, bD.bi.nl, bC.al, bC.ar, bC.nl, bC.nr]
  rw [bA.bi.sy x i, bA.bi.sy x' i, bD.bi.sy y k, bD.bi.sy y' k]
  generalize A x x = a1
  generalize A i x = a2
  generalize A i i = a3
  generalize A x' x' = a4
  generalize A i x' = a5
  generalize D y y = d1
  generalize D k y = d2
  generalize D k k = d3
  generalize D y' y' = d4
  generalize D k y' = d5
  generalize C x y = c1
  generalize C x k = c2
  generalize C i y = c3
  generalize C i k = c4
  generalize C x' y' = c5
  generalize C x' k = c6
  generalize C i y' = c7
  unfold tw
  lib_ring

variable (K A C) in
/-- the form after the first step -/
def St (G : X → X) (x v : X) : R := K.add (A x v) (C v (G x))

variable (K ad ng sc ze A C) in
/-- a good first step -/
def Gd (G : X → X) : Prop := Lb K ad ng sc ze (St K A C G) ∧ ∀ x, O.le K.zero (St K A C G x x)

variable (K ad ng sc ze) in
/-- **definite forms can be inverted against biadditive forms** -/
def Sl : Prop := ∀ N B, Lb K ad ng sc ze N → Bl K ad ng sc ze B → (∀ x, O.le K.zero (N x x)) → (∀ x, N x x = K.zero → x = ze) → ∃ J : X → X, ∀ x v, N (J x) v = B x v

/-- the negative -/
theorem bl_ng : Bl K ad ng sc ze C → Bl K ad ng sc ze (fun x y => K.neg (C x y)) := fun b => {
  al := fun x y z => by
    rw [b.al]
    lib_ring
  ar := fun x y z => by
    rw [b.ar]
    lib_ring
  nl := fun x z => by rw [b.nl]
  nr := fun x z => by rw [b.nr]
  sl := fun c x z => by
    rw [b.sl]
    lib_ring
  sr := fun c x z => by
    rw [b.sr]
    lib_ring
  zl := fun z => by
    rw [b.zl]
    lib_ring
  zr := fun z => by
    rw [b.zr]
    lib_ring }

variable (q0 : ∀ x y, O.le K.zero (q K A C D x y))

/-- the value along one step -/
theorem val (G G' : X → X) (e : ∀ x v, K.add (D (G' x) v) (St K A C G (G' x) v) = K.neg (C x v)) (x : X) :
    St K A C G' x x = K.add (q K A C D x (G' x)) (St K A C G (G' x) (G' x)) := by
  have d := e x (G' x)
  unfold q
  show K.add (A x x) (C x (G' x)) = _
  generalize St K A C G (G' x) (G' x) = x1 at d ⊢
  generalize D (G' x) (G' x) = x2 at d ⊢
  have d' : x1 = K.add (K.neg (C x (G' x))) (K.neg x2) := by
    rw [← d]
    lib_ring
  rw [d']
  generalize C x (G' x) = x3
  generalize A x x = x4
  unfold tw
  lib_ring

include bA bD bC q0 in
/-- **the Riccati recursion** -/
theorem ric (G G' : X → X) (g : Gd K O ad ng sc ze A C G) (e : ∀ x v, K.add (D (G' x) v) (St K A C G (G' x) v) = K.neg (C x v)) : Gd K O ad ng sc ze A C G' := by
  have s : ∀ x v, C v (G' x) = C x (G' v) := fun x v => by
    have a := e v (G' x)
    have b := e x (G' v)
    rw [bD.bi.sy, g.1.bi.sy] at a
    have c := a.symm.trans b
    refine Eq.trans (b := K.neg (K.neg (C v (G' x)))) (by lib_ring) ?_
    rw [c]
    lib_ring
  refine ⟨{ bi := { sy := fun x y => ?_, ar := fun z x y => ?_, nr := fun z x => ?_ }, sr := fun c z x => ?_, zr := fun z => ?_ }, fun x => ?_⟩
  · show K.add (A x y) (C y (G' x)) = K.add (A y x) (C x (G' y))
    rw [bA.bi.sy x y, s x y]
  · show K.add (A z (ad x y)) (C (ad x y) (G' z)) = K.add (K.add (A z x) (C x (G' z))) (K.add (A z y) (C y (G' z)))
    rw [bA.bi.ar, bC.al]
    lib_ring
  · show K.add (A z (ng x)) (C (ng x) (G' z)) = K.neg (K.add (A z x) (C x (G' z)))
    rw [bA.bi.nr, bC.nl]
    lib_ring
  · show K.add (A z (sc c x)) (C (sc c x) (G' z)) = K.mul c (K.add (A z x) (C x (G' z)))
    rw [bA.sr, bC.sl]
    lib_ring
  · show K.add (A z ze) (C ze (G' z)) = K.zero
    rw [bA.zr, bC.zl]
    lib_ring
  · rw [val G G' e x]
    exact nn_add K O _ _ (q0 _ _) (g.2 _)

variable (D0 : ∀ x, O.le K.zero (D x x)) (Q0 : ∀ x y, q K A C D x y = K.zero → D x x = K.zero → x = ze)

/-- two nonnegative numbers with the sum 0 -/
theorem two0 (a b : R) (a0 : O.le K.zero a) (b0 : O.le K.zero b) (h : K.add a b = K.zero) : a = K.zero ∧ b = K.zero := by
  have t : ∀ a b, O.le K.zero a → O.le K.zero b → K.add a b = K.zero → a = K.zero := fun a b a0 b0 h =>
    O.le_antisymm _ _ (of_cert K O _ _ _ b0 (by
      refine Eq.trans (b := K.add (K.add b (K.neg (K.add a b))) K.zero) (by lib_ring) ?_
      rw [h]
      lib_ring)) a0
  exact ⟨t a b a0 b0 h, t b a b0 a0 (by rw [K.add_comm]; exact h)⟩

/-- the zeros of the form after the first step are zeros of a step -/
def Zs (G : X → X) : Prop := ∀ x, St K A C G x x = K.zero → ∃ y, q K A C D x y = K.zero

include D0 Q0 in
/-- **the form of the next step is definite** -/
theorem dfn (G : X → X) (g : Gd K O ad ng sc ze A C G) (z : Zs (K := K) (A := A) (C := C) (D := D) G) (x : X) (h : K.add (D x x) (St K A C G x x) = K.zero) : x = ze := by
  obtain ⟨a, b⟩ := two0 O _ _ (D0 x) (g.2 x) h
  obtain ⟨y, e⟩ := z x b
  exact Q0 x y e a

include bA bD bC q0 D0 Q0 in
/-- **the classical path** -/
theorem path (H : Sl K O ad ng sc ze) : ∀ n, ∃ G, Gd K O ad ng sc ze A C G ∧ Zs (K := K) (A := A) (C := C) (D := D) G ∧
    ∀ δ, ∃ h : Nat → X, h 0 = δ ∧ h 1 = G δ ∧ (∀ t, h (n + 1 + t) = ze) ∧ ∀ t s, t + s + 1 = n → E3 K A C D (h t) (h (t + 1)) (h (t + 2))
  | 0 => by
    have z : ∀ x v, St K A C (fun _ => ze) x v = A x v := fun x v => by
      show K.add (A x v) (C v ze) = A x v
      rw [bC.zr]
      lib_ring
    have q1 : ∀ x, q K A C D x ze = A x x := fun x => by
      unfold q tw
      rw [bC.zr, bD.zr]
      lib_ring
    refine ⟨fun _ => ze, ⟨{ bi := { sy := fun x y => ?_, ar := fun z' x y => ?_, nr := fun z' x => ?_ }, sr := fun c z' x => ?_, zr := fun z' => ?_ }, fun x => ?_⟩, fun x h => ⟨ze, ?_⟩,
      fun δ => ⟨bf δ (fun _ => ze), rfl, rfl, fun t => ?_, fun t s e => absurd e (fun e => Nat.noConfusion e)⟩⟩
    · rw [z, z, bA.bi.sy]
    · rw [z, z, z, bA.bi.ar]
    · rw [z, z, bA.bi.nr]
    · rw [z, z, bA.sr]
    · rw [z, bA.zr]
    · rw [z, ← q1]
      exact q0 _ _
    · rw [q1, ← z]
      exact h
    · rw [show 0 + 1 + t = t + 1 by lib_nat]
      rfl
  | n + 1 => by
    obtain ⟨G, g, z, hG⟩ := path H n
    obtain ⟨G', e⟩ := H (fun x v => K.add (D x v) (St K A C G x v)) (fun x v => K.neg (C x v)) (lb_ad bD g.1) (bl_ng bC) (fun x => nn_add K O _ _ (D0 x) (g.2 x))
      (fun x h => dfn O D0 Q0 G g z x h)
    refine ⟨G', ric O bA bD bC q0 G G' g e, fun x h => ⟨G' x, ?_⟩, fun δ => ?_⟩
    · rw [val G G' e x] at h
      exact (two0 O _ _ (q0 _ _) (g.2 _) h).1
    · obtain ⟨h, h0, h1, h2, h3⟩ := hG (G' δ)
      refine ⟨bf δ h, rfl, h0, fun t => ?_, fun t s q => ?_⟩
      · rw [show n + 1 + 1 + t = (n + 1 + t) + 1 by lib_nat]
        exact h2 t
      · cases t with
        | zero =>
          show E3 K A C D δ (h 0) (h 1)
          rw [h0, h1]
          intro v
          have d := e δ v
          have d' : K.add (D (G' δ) v) (K.add (A (G' δ) v) (C v (G (G' δ)))) = K.neg (C δ v) := d
          refine Eq.trans (b := K.add (C δ v) (K.add (D (G' δ) v) (K.add (A (G' δ) v) (C v (G (G' δ)))))) (by lib_ring) ?_
          rw [d']
          lib_ring
        | succ t => exact h3 t s (Nat.succ.inj ((show t + s + 1 + 1 = t + 1 + s + 1 by lib_nat).trans q))

end GenSwap
#print axioms GenSwap.step
#print axioms GenSwap.bl_ng
#print axioms GenSwap.val
#print axioms GenSwap.ric
#print axioms GenSwap.two0
#print axioms GenSwap.dfn
#print axioms GenSwap.path
