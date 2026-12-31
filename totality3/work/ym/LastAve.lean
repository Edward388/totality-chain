/-
  ym/LastAve — T45, CL1-b3 (Band0, region of BandP, step 47m-11s): the form at the last point of a classical path is at most 1 / (2 n) of the form at its first point,
  without any gap.
  Hs is the set of the vectors which are time links only: the first point of a step does not see them.  J₁ u is the best choice of the time links for a step which
  leaves u, J₂ u the best correction of the time links of a step which arrives at u.
    aa u     = A(u, u) − D(J₁ u, J₁ u), the form of a step from u to 0 with the best time links
    dd u     = D(u + J₂ u, u + J₂ u), the form of a step from 0 to u with the best time links;  the hypothesis aa = dd says that the step can be turned round
    red      **with the best time links the step is ≥ 0**: 2 |C(x, y + J₂ y)| ≤ aa x + dd y
    conv     **aa is convex along a classical path**
    fin      at the last point aa(h_n) + 2 A(h_n, h_n) ≤ aa(h_(n-1))
    last     **2 n A(h_n, h_n) ≤ aa(h_0) ≤ A(h_0, h_0)**
  No lower bound of the form is used, so the estimate does not see how near the holonomies are to special ones; it is a power of the time and not exponential.
  J₁, J₂ and aa = dd are hypotheses here, not shown for the lattice.  Lean 4 core only, no axioms.
-/
import ym.GenLast

namespace LastAve

open YMChain UVRec
open FormSwap (tw)
open ClassPath (Lb)
open GenSwap (Bl E3 q)
open SU2Char (cN)

/-! ## convex sequences -/

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem down (a : Nat → R) (L : R) (n : Nat) (hc : ∀ t s, t + s + 2 = n → O.le (tw K (a (t + 1))) (K.add (a t) (a (t + 2)))) (hf : ∀ t, t + 1 = n → O.le (K.add (a (t + 1)) L) (a t)) :
    ∀ s t, t + s + 1 = n → O.le (K.add (a (t + 1)) L) (a t)
  | 0, t, e => hf t e
  | s + 1, t, e => by
    have i := down a L n hc hf s (t + 1) ((show t + 1 + s + 1 = t + (s + 1) + 1 by lib_nat).trans e)
    have c := hc t s ((show t + s + 2 = t + (s + 1) + 1 by lib_nat).trans e)
    refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ i) (to_sub K O _ _ c)) ?_
    show K.add (a t) (K.neg (K.add (a (t + 1)) L)) = K.add (K.add (a (t + 1)) (K.neg (K.add (a (t + 2)) L))) (K.add (K.add (a t) (a (t + 2))) (K.neg (tw K (a (t + 1)))))
    unfold tw
    lib_ring

/-- **the decrease at the end holds at every time** -/
theorem all (a : Nat → R) (L : R) (n : Nat) (hc : ∀ t s, t + s + 2 = n → O.le (tw K (a (t + 1))) (K.add (a t) (a (t + 2)))) (hf : ∀ t, t + 1 = n → O.le (K.add (a (t + 1)) L) (a t)) :
    ∀ s t, t + s = n → O.le (K.add (a n) (K.mul (cN K s) L)) (a t)
  | 0, t, e => by
    have e' : t = n := e
    rw [e']
    refine R2aAbs.leq K O _ _ ?_
    show K.add (a n) (K.mul K.zero L) = a n
    lib_ring
  | s + 1, t, e => by
    have i := all a L n hc hf s (t + 1) ((show t + 1 + s = t + (s + 1) by lib_nat).trans e)
    have d := down K O a L n hc hf s t e
    refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ i) (to_sub K O _ _ d)) ?_
    show K.add (a t) (K.neg (K.add (a n) (K.mul (K.add K.one (cN K s)) L))) = _
    lib_ring
end

section
variable {R : Type} {K : DetChain.CRing R} (O : ORing K) {X : Type} {ad : X → X → X} {ng : X → X} {sc : R → X → X} {ze : X}
  {A C D : X → X → R} (bA : Lb K ad ng sc ze A) (bD : Lb K ad ng sc ze D) (bC : Bl K ad ng sc ze C) (q0 : ∀ x y, O.le K.zero (q K A C D x y))
  (Hs : X → Prop) (zA : ∀ η, Hs η → ∀ v, A η v = K.zero) (zC : ∀ η, Hs η → ∀ v, C η v = K.zero)
  (J1 J2 : X → X) (s1 : ∀ u, Hs (J1 u)) (s2 : ∀ u, Hs (J2 u)) (o1 : ∀ u η, Hs η → K.add (D (J1 u) η) (C u η) = K.zero) (o2 : ∀ u η, Hs η → D (ad u (J2 u)) η = K.zero)

variable (K A D) in
/-- the form of a step to 0 with the best time links -/
def aa (u : X) : R := K.add (A u u) (K.neg (D (J1 u) (J1 u)))
variable (ad D) in
/-- the form of a step from 0 with the best time links -/
def dd (u : X) : R := D (ad u (J2 u)) (ad u (J2 u))

include bD in
theorem neg_of (a b : R) (h : K.add a b = K.zero) : a = K.neg b := by
  refine Eq.trans (b := K.add (K.add a b) (K.neg b)) (by lib_ring) ?_
  rw [h]
  lib_ring

include bA bD bC q0 s1 o1 o2 in
/-- **the step with the best time links** -/
theorem red (x y : X) : O.le K.zero (K.add (K.add (aa K A D J1 x) (tw K (C x (ad y (J2 y))))) (dd ad D J2 y)) := by
  refine O.le_trans _ _ _ (q0 x (ad (ad y (J2 y)) (J1 x))) (R2aAbs.leq K O _ _ ?_)
  have e1 := neg_of bD _ _ (o1 x (J1 x) (s1 x))
  have e2 := o2 y (J1 x) (s1 x)
  unfold aa dd q
  rw [bC.ar x (ad y (J2 y)) (J1 x), bD.bi.ar (ad (ad y (J2 y)) (J1 x)) (ad y (J2 y)) (J1 x), bD.bi.al (ad y (J2 y)) (J1 x) (ad y (J2 y)), bD.bi.al (ad y (J2 y)) (J1 x) (J1 x), bD.bi.sy (J1 x) (ad y (J2 y)), e2, e1]
  generalize C x (ad y (J2 y)) = c1
  generalize C x (J1 x) = c2
  generalize D (ad y (J2 y)) (ad y (J2 y)) = d1
  generalize A x x = a1
  unfold tw
  lib_ring

include bA bD bC q0 s1 o1 o2 in
/-- with the other sign -/
theorem red' (x y : X) : O.le (K.neg (tw K (C x (ad y (J2 y))))) (K.add (aa K A D J1 x) (dd ad D J2 y)) :=
  of_cert K O _ _ _ (red O bA bD bC q0 Hs J1 J2 s1 o1 o2 x y) (by
    generalize C x (ad y (J2 y)) = c1
    generalize aa K A D J1 x = a1
    generalize dd ad D J2 y = d1
    lib_ring)

include bA bD bC zA zC in
/-- the equation for the time links -/
theorem elh (x y z : X) (e : E3 K A C D x y z) (η : X) (hη : Hs η) : K.add (D y η) (C x η) = K.zero := by
  have a := e η
  rw [bA.bi.sy y η, zA η hη, zC η hη] at a
  refine Eq.trans ?_ a
  lib_ring

include bA bD bC zA zC s2 o2 in
/-- the equation tested with the best second point -/
theorem elw (x y z : X) (e : E3 K A C D x y z) : K.add (K.add (dd ad D J2 y) (C x (ad y (J2 y)))) (K.add (A y y) (C y z)) = K.zero := by
  have a := e (ad y (J2 y))
  have b := o2 y (J2 y) (s2 y)
  have d : D y (ad y (J2 y)) = dd ad D J2 y := by
    unfold dd
    rw [bD.bi.al y (J2 y) (ad y (J2 y)), bD.bi.sy (J2 y) (ad y (J2 y)), b]
    lib_ring
  rw [d, bA.bi.ar, bA.bi.sy y (J2 y), zA _ (s2 y), bC.al, zC _ (s2 y)] at a
  refine Eq.trans ?_ a
  lib_ring

include bA bD bC zA zC s1 s2 o1 o2 in
/-- the time links of a classical path are the best ones -/
theorem mix (y z : X) (e : ∀ η, Hs η → K.add (D z η) (C y η) = K.zero) : K.add (A y y) (C y z) = K.add (aa K A D J1 y) (C y (ad z (J2 z))) := by
  have a := neg_of bD _ _ (o1 y (J2 z) (s2 z))
  have b := neg_of bD _ _ (o1 y (J1 y) (s1 y))
  have c := neg_of bD _ _ (e (J1 y) (s1 y))
  have d := o2 z (J1 y) (s1 y)
  rw [bD.bi.al, c, ← b, bD.bi.sy (J2 z) (J1 y), a] at d
  have d' : C y (J2 z) = D (J1 y) (J1 y) := by
    refine Eq.trans (b := K.add (D (J1 y) (J1 y)) (K.neg (K.add (D (J1 y) (J1 y)) (K.neg (C y (J2 z)))))) (by lib_ring) ?_
    rw [d]
    lib_ring
  unfold aa
  rw [bC.ar, d']
  lib_ring

variable (tr : ∀ u, aa K A D J1 u = dd ad D J2 u)

include bA bD bC q0 zA zC s1 s2 o1 o2 tr in
/-- **convexity along a classical path** -/
theorem conv (w x y z : X) (e : E3 K A C D w x y) (e' : E3 K A C D x y z) : O.le (tw K (aa K A D J1 x)) (K.add (aa K A D J1 w) (aa K A D J1 y)) := by
  have a := elw bA bD bC Hs zA zC J2 s2 o2 w x y e
  rw [mix bA bD bC Hs zA zC J1 J2 s1 s2 o1 o2 x y (elh bA bD bC Hs zA zC x y z e')] at a
  have r1 := red' O bA bD bC q0 Hs J1 J2 s1 o1 o2 w x
  have r2 := red' O bA bD bC q0 Hs J1 J2 s1 o1 o2 x y
  rw [← tr] at a r1 r2
  generalize C w (ad x (J2 x)) = c1 at a r1
  generalize C x (ad y (J2 y)) = c2 at a r2
  generalize aa K A D J1 x = a1 at a r1 r2 ⊢
  generalize aa K A D J1 w = a0 at r1 ⊢
  generalize aa K A D J1 y = a2 at r2 ⊢
  have c : c1 = K.neg (K.add a1 (K.add a1 c2)) := by
    refine Eq.trans (b := K.add (K.add (K.add a1 c1) (K.add a1 c2)) (K.neg (K.add a1 (K.add a1 c2)))) (by lib_ring) ?_
    rw [a]
    lib_ring
  rw [c] at r1
  refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ r1) (to_sub K O _ _ r2)) ?_
  unfold tw
  lib_ring

include bA bD bC q0 zA zC s1 s2 o1 o2 tr in
/-- **the last point** -/
theorem fin (w x : X) (e : E3 K A C D w x ze) : O.le (K.add (aa K A D J1 x) (tw K (A x x))) (aa K A D J1 w) := by
  have a := elw bA bD bC Hs zA zC J2 s2 o2 w x ze e
  rw [bC.zr] at a
  have r1 := red' O bA bD bC q0 Hs J1 J2 s1 o1 o2 w x
  rw [← tr] at a r1
  generalize C w (ad x (J2 x)) = c1 at a r1
  generalize aa K A D J1 x = a1 at a r1 ⊢
  generalize aa K A D J1 w = a0 at r1 ⊢
  generalize A x x = a2 at a ⊢
  have c : c1 = K.neg (K.add a1 a2) := by
    refine Eq.trans (b := K.add (K.add (K.add a1 c1) (K.add a2 K.zero)) (K.neg (K.add a1 a2))) (by lib_ring) ?_
    rw [a]
    lib_ring
  rw [c] at r1
  refine of_cert K O _ _ _ (to_sub K O _ _ r1) ?_
  unfold tw
  lib_ring

include bA bD bC q0 zA zC s1 s2 o1 o2 tr in
/-- **the last point against the first one** -/
theorem last (n : Nat) (h : Nat → X) (E : ∀ t s, t + s + 1 = n → E3 K A C D (h t) (h (t + 1)) (h (t + 2))) (hT : h (n + 1) = ze) (D0 : ∀ u, O.le K.zero (D u u)) :
    O.le (K.mul (cN K n) (tw K (A (h n) (h n)))) (A (h 0) (h 0)) := by
  have c := all K O (fun t => aa K A D J1 (h t)) (tw K (A (h n) (h n))) n
    (fun t s e => conv O bA bD bC q0 Hs zA zC J1 J2 s1 s2 o1 o2 tr (h t) (h (t + 1)) (h (t + 2)) (h (t + 3)) (E t (s + 1) e) (E (t + 1) s ((show t + 1 + s + 1 = t + s + 2 by lib_nat).trans e)))
    (fun t e => by
      have f := E t 0 e
      have z : h (t + 2) = ze := by rw [show t + 2 = (t + 1) + 1 from rfl, e]; exact hT
      rw [z] at f
      have g := fin O bA bD bC q0 Hs zA zC J1 J2 s1 s2 o1 o2 tr (h t) (h (t + 1)) f
      rw [← e]
      exact g)
    n 0 (Nat.zero_add n)
  have p : O.le K.zero (aa K A D J1 (h n)) := by
    rw [tr]
    exact D0 _
  have g : O.le K.zero (D (J1 (h 0)) (J1 (h 0))) := D0 _
  have c' : O.le (K.add (aa K A D J1 (h n)) (K.mul (cN K n) (tw K (A (h n) (h n))))) (aa K A D J1 (h 0)) := c
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ p g) (to_sub K O _ _ c')) ?_
  generalize aa K A D J1 (h n) = x1
  generalize K.mul (cN K n) (tw K (A (h n) (h n))) = x2
  unfold aa
  lib_ring
end

end LastAve
#print axioms LastAve.down
#print axioms LastAve.all
#print axioms LastAve.neg_of
#print axioms LastAve.red
#print axioms LastAve.red'
#print axioms LastAve.elh
#print axioms LastAve.elw
#print axioms LastAve.mix
#print axioms LastAve.conv
#print axioms LastAve.fin
#print axioms LastAve.last
