/-
  ym/GenLast — T45, CL1-b3 (Band0, region of BandP, step 47m-11r): the exchange up to the last time, and the size of what is left there.
  The path h of ym/GenSwap.path solves the classical equation at the times 1, …, n and h_(n+1) = 0.  At the time n + 1 no equation is needed:
    two      q(x + i, y + k) + q(x' − i, y' − k) = q(x, y) + q(x', y') + P(x − x' + i) + R(y − y' + k), with P, R linear, for any i, k
    ex_fin   **the exact exchange of ym/StepNear at the times ≤ n, where the last term is −R = −2 C(h_n, ·) − 2 D(h_(n+1), ·)**
    cs       κ 2 |C(x, v)| ≤ κ² A(x, x) + D(v, v) for every κ, since the step is ≥ 0
    en_ad    **the energy of h + d is the energy of h plus that of d, for d = 0 at the two ends**
    last     **A(h_n, h_n) is at most the energy of any path k from h_0 to 0**
  So the term left at the last time is bounded by the energy of a path which we choose, for example the linear one.  That this is small enough in the massive
  directions is not shown here.  Lean 4 core only, no axioms.
-/
import ym.StepNear

namespace GenLast

open YMChain UVRec
open FormSwap (Bi tw)
open ClassPath (Lb)
open GenSwap (Bl E3 q P)
open RadMom (ab)

variable {R : Type} {K : DetChain.CRing R} (O : ORing K) {X : Type} {ad : X → X → X} {ng : X → X} {sc : R → X → X} {ze : X}
  {A C D : X → X → R} (bA : Lb K ad ng sc ze A) (bD : Lb K ad ng sc ze D) (bC : Bl K ad ng sc ze C)

variable (K A C) in
/-- the linear part at the first point -/
def Pp (i k v : X) : R := tw K (K.add (A i v) (C v k))
variable (K C D) in
/-- the linear part at the second point -/
def Rr (i k v : X) : R := tw K (K.add (C i v) (D k v))

include bA bD bC in
/-- **the exchange in one step, without an equation** -/
theorem two (i k x x' y y' : X) : K.add (q K A C D (ad x i) (ad y k)) (q K A C D (ad x' (ng i)) (ad y' (ng k))) =
    K.add (K.add (q K A C D x y) (q K A C D x' y')) (K.add (Pp K A C i k (ad (ad x (ng x')) i)) (Rr K C D i k (ad (ad y (ng y')) k))) := by
  unfold Pp Rr q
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

include bA bD bC in
/-- the step at a sum -/
theorem sum (x y u v : X) : q K A C D (ad x u) (ad y v) = K.add (K.add (q K A C D x y) (q K A C D u v)) (K.add (Pp K A C x y u) (Rr K C D x y v)) := by
  unfold Pp Rr q
  simp only [bA.bi.ar, bA.bi.al, bD.bi.ar, bD.bi.al, bC.al, bC.ar]
  rw [bA.bi.sy u x, bD.bi.sy v y]
  generalize A x x = a1
  generalize A x u = a2
  generalize A u u = a3
  generalize D y y = d1
  generalize D y v = d2
  generalize D v v = d3
  generalize C x y = c1
  generalize C x v = c2
  generalize C u y = c3
  generalize C u v = c4
  unfold tw
  lib_ring

/-- the equation joins the two linear parts -/
theorem join (x y z v : X) (e : E3 K A C D x y z) : K.add (Rr K C D x y v) (Pp K A C y z v) = K.zero := by
  have h := e v
  unfold Rr Pp tw
  refine Eq.trans (b := K.add (K.add (K.add (D y v) (C x v)) (K.add (A y v) (C v z))) (K.add (K.add (D y v) (C x v)) (K.add (A y v) (C v z)))) (by lib_ring) ?_
  rw [h]
  lib_ring

variable (q0 : ∀ x y, O.le K.zero (q K A C D x y))

include bC q0 bA bD in
/-- **the mixed part** -/
theorem cs (κ : R) (x v : X) : ab K O (K.mul κ (tw K (C x v))) (K.add (K.mul (K.mul κ κ) (A x x)) (D v v)) := by
  have p := q0 (sc κ x) v
  have m := q0 (sc κ x) (ng v)
  unfold q at p m
  rw [bA.sr, bA.bi.sy, bA.sr, bC.sl] at p m
  rw [bC.nr, bD.bi.nr, bD.bi.nl] at m
  constructor
  · refine of_cert K O _ _ _ m ?_
    generalize A x x = a1
    generalize C x v = c1
    generalize D v v = d1
    unfold tw
    lib_ring
  · refine of_cert K O _ _ _ p ?_
    generalize A x x = a1
    generalize C x v = c1
    generalize D v v = d1
    unfold tw
    lib_ring

/-! ## the energy of a path -/

variable (K A C D) in
/-- the energy of the steps 0, …, n -/
def En (h : Nat → X) : Nat → R
  | 0 => q K A C D (h 0) (h 1)
  | n + 1 => K.add (q K A C D (h 0) (h 1)) (En (fun t => h (t + 1)) n)

include bA bD bC in
/-- the energy of a sum -/
theorem en_s : ∀ n (h d : Nat → X), (∀ t s, t + s + 1 = n → E3 K A C D (h t) (h (t + 1)) (h (t + 2))) →
    En K A C D (fun t => ad (h t) (d t)) n = K.add (K.add (En K A C D h n) (En K A C D d n)) (K.add (Pp K A C (h 0) (h 1) (d 0)) (Rr K C D (h n) (h (n + 1)) (d (n + 1))))
  | 0, h, d, _ => sum bA bD bC (h 0) (h 1) (d 0) (d 1)
  | n + 1, h, d, E => by
    have i := en_s n (fun t => h (t + 1)) (fun t => d (t + 1)) (fun t s e => E (t + 1) s ((show t + 1 + s + 1 = t + s + 1 + 1 by lib_nat).trans (congrArg (· + 1) e)))
    have j := join (h 0) (h 1) (h 2) (d 1) (E 0 n (by lib_nat))
    show K.add (q K A C D (ad (h 0) (d 0)) (ad (h 1) (d 1))) (En K A C D (fun t => ad (h (t + 1)) (d (t + 1))) n) =
      K.add (K.add (K.add (q K A C D (h 0) (h 1)) (En K A C D (fun t => h (t + 1)) n)) (K.add (q K A C D (d 0) (d 1)) (En K A C D (fun t => d (t + 1)) n)))
        (K.add (Pp K A C (h 0) (h 1) (d 0)) (Rr K C D (h (n + 1)) (h (n + 1 + 1)) (d (n + 1 + 1))))
    rw [sum bA bD bC (h 0) (h 1) (d 0) (d 1), i]
    show K.add (K.add (K.add (q K A C D (h 0) (h 1)) (q K A C D (d 0) (d 1))) (K.add (Pp K A C (h 0) (h 1) (d 0)) (Rr K C D (h 0) (h 1) (d 1))))
        (K.add (K.add (En K A C D (fun t => h (t + 1)) n) (En K A C D (fun t => d (t + 1)) n)) (K.add (Pp K A C (h 1) (h 2) (d 1)) (Rr K C D (h (n + 1)) (h (n + 1 + 1)) (d (n + 1 + 1))))) = _
    generalize Rr K C D (h 0) (h 1) (d 1) = x1 at j ⊢
    generalize Pp K A C (h 1) (h 2) (d 1) = x2 at j ⊢
    generalize En K A C D (fun t => h (t + 1)) n = x3
    generalize En K A C D (fun t => d (t + 1)) n = x4
    generalize Rr K C D (h (n + 1)) (h (n + 1 + 1)) (d (n + 1 + 1)) = x5
    generalize Pp K A C (h 0) (h 1) (d 0) = x6
    generalize q K A C D (h 0) (h 1) = x7
    generalize q K A C D (d 0) (d 1) = x8
    have j' : x2 = K.neg x1 := by
      refine Eq.trans (b := K.add (K.add x1 x2) (K.neg x1)) (by lib_ring) ?_
      rw [j]
      lib_ring
    rw [j']
    lib_ring

include bA bD bC in
/-- **displacements which vanish at the two ends** -/
theorem en_ad (n : Nat) (h d : Nat → X) (E : ∀ t s, t + s + 1 = n → E3 K A C D (h t) (h (t + 1)) (h (t + 2))) (d0 : d 0 = ze) (d1 : d (n + 1) = ze) :
    En K A C D (fun t => ad (h t) (d t)) n = K.add (En K A C D h n) (En K A C D d n) := by
  rw [en_s bA bD bC n h d E, d0, d1]
  unfold Pp Rr tw
  rw [bA.zr, bC.zl, bC.zr, bD.zr]
  lib_ring

include q0 in
theorem en_nn : ∀ n (h : Nat → X), O.le K.zero (En K A C D h n)
  | 0, _ => q0 _ _
  | n + 1, h => nn_add K O _ _ (q0 _ _) (en_nn n (fun t => h (t + 1)))

include q0 in
/-- the last step -/
theorem en_l : ∀ n (h : Nat → X), O.le (q K A C D (h n) (h (n + 1))) (En K A C D h n)
  | 0, _ => O.le_refl _
  | n + 1, h => O.le_trans _ _ _ (en_l n (fun t => h (t + 1))) (of_cert K O _ _ _ (q0 (h 0) (h 1)) (by
    show K.add (K.add (q K A C D (h 0) (h 1)) (En K A C D (fun t => h (t + 1)) n)) (K.neg (En K A C D (fun t => h (t + 1)) n)) = _
    lib_ring))

include bA bD bC q0 in
/-- **the energy at the last time** -/
theorem last (n : Nat) (h k d : Nat → X) (E : ∀ t s, t + s + 1 = n → E3 K A C D (h t) (h (t + 1)) (h (t + 2))) (hT : h (n + 1) = ze) (d0 : d 0 = ze) (d1 : d (n + 1) = ze)
    (hk : ∀ t, k t = ad (h t) (d t)) : O.le (A (h n) (h n)) (En K A C D k n) := by
  have cg : ∀ n (k k' : Nat → X), (∀ t, k t = k' t) → En K A C D k n = En K A C D k' n := fun n => by
    induction n with
    | zero =>
      intro k k' e
      show q K A C D (k 0) (k 1) = q K A C D (k' 0) (k' 1)
      rw [e, e]
    | succ n ih =>
      intro k k' e
      show K.add (q K A C D (k 0) (k 1)) (En K A C D (fun t => k (t + 1)) n) = K.add (q K A C D (k' 0) (k' 1)) (En K A C D (fun t => k' (t + 1)) n)
      rw [e, e, ih _ _ (fun t => e (t + 1))]
  have l := en_l O q0 n h
  have e : q K A C D (h n) (h (n + 1)) = A (h n) (h n) := by
    unfold q tw
    rw [hT, bC.zr, bD.zr]
    lib_ring
  rw [e] at l
  refine O.le_trans _ _ _ l (of_cert K O _ _ _ (en_nn O q0 n d) ?_)
  rw [cg n k _ hk, en_ad bA bD bC n h d E d0 d1]
  lib_ring

end GenLast

namespace GenLast

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open ClassPath (Lb)
open GenSwap (Bl E3)
open StepNear (Exn qf)

variable {S X : Type} {ad : X → X → X} {ng : X → X} {sc : Q → X → X} {ze : X} {B C D : X → X → Q}
  (bB : Lb ratR ad ng sc ze B) (bD : Lb ratR ad ng sc ze D) (bC : Bl ratR ad ng sc ze C)

/-- the term at each time: P at the time 0, and −R later -/
def ft (B C D : X → X → Q) (h : Nat → X) : Nat → X → Q
  | 0, v => Pp ratR B C (h 0) (h 1) v
  | t + 1, v => ratR.neg (Rr ratR C D (h t) (h (t + 1)) v)

include bB bD bC in
/-- **the exchange at the times ≤ n** -/
theorem ex_fin (h : Nat → X) (n : Nat) (E : ∀ t s, t + s + 1 = n → E3 ratR B C D (h t) (h (t + 1)) (h (t + 2))) (μ ν : X → Q) (ma : ∀ u v, μ (ad u v) = ratR.add (μ u) (μ v))
    (mn : ∀ u, μ (ng u) = ratR.neg (μ u)) (na : ∀ u v, ν (ad u v) = ratR.add (ν u) (ν v)) (nn : ∀ u, ν (ng u) = ratR.neg (ν u)) (c : Q) (φ : S → X) :
    Exn (fun x y => qf B C D μ ν c (φ x) (φ y)) (fun t x y => qf B C D μ ν c (ad (φ x) (h t)) (ad (φ y) (h (t + 1)))) (fun t x y => qf B C D μ ν c (ad (φ x) (ng (h t))) (ad (φ y) (ng (h (t + 1)))))
      (fun t x x' => ft B C D h t (ad (ad (φ x) (ng (φ x'))) (h t))) n := fun t j e x x' y y' => by
  have s := two bB bD bC (h t) (h (t + 1)) (φ x) (φ x') (φ y) (φ y')
  have f : ft B C D h t (ad (ad (φ x) (ng (φ x'))) (h t)) = Pp ratR B C (h t) (h (t + 1)) (ad (ad (φ x) (ng (φ x'))) (h t)) := by
    cases t with
    | zero => rfl
    | succ t =>
      have j' := join (K := ratR) (h t) (h (t + 1)) (h (t + 2)) (ad (ad (φ x) (ng (φ x'))) (h (t + 1))) (E t j ((show t + j + 1 = t + 1 + j by lib_nat).trans e.symm))
      show ratR.neg (Rr ratR C D (h t) (h (t + 1)) (ad (ad (φ x) (ng (φ x'))) (h (t + 1)))) = Pp ratR B C (h (t + 1)) (h (t + 2)) (ad (ad (φ x) (ng (φ x'))) (h (t + 1)))
      generalize Rr ratR C D (h t) (h (t + 1)) (ad (ad (φ x) (ng (φ x'))) (h (t + 1))) = x1 at j' ⊢
      generalize Pp ratR B C (h (t + 1)) (h (t + 2)) (ad (ad (φ x) (ng (φ x'))) (h (t + 1))) = x2 at j' ⊢
      refine Eq.trans (b := ratR.add (ratR.neg (ratR.add x1 x2)) x2) ?_ (by rw [j']; lib_ring)
      lib_ring
  show ratR.add (ratR.add (qf B C D μ ν c (ad (φ x) (h t)) (ad (φ y) (h (t + 1)))) (qf B C D μ ν c (ad (φ x') (ng (h t))) (ad (φ y') (ng (h (t + 1))))))
      (ratR.neg (Rr ratR C D (h t) (h (t + 1)) (ad (ad (φ y) (ng (φ y'))) (h (t + 1))))) =
    ratR.add (ratR.add (qf B C D μ ν c (φ x) (φ y)) (qf B C D μ ν c (φ x') (φ y'))) (ft B C D h t (ad (ad (φ x) (ng (φ x'))) (h t)))
  rw [f]
  unfold qf
  rw [ma, ma, mn, na, na, nn]
  generalize Rr ratR C D (h t) (h (t + 1)) (ad (ad (φ y) (ng (φ y'))) (h (t + 1))) = x1 at s ⊢
  generalize Pp ratR B C (h t) (h (t + 1)) (ad (ad (φ x) (ng (φ x'))) (h t)) = x2 at s ⊢
  generalize GenSwap.q ratR B C D (ad (φ x) (h t)) (ad (φ y) (h (t + 1))) = x3 at s ⊢
  generalize GenSwap.q ratR B C D (ad (φ x') (ng (h t))) (ad (φ y') (ng (h (t + 1)))) = x4 at s ⊢
  generalize GenSwap.q ratR B C D (φ x) (φ y) = x5 at s ⊢
  generalize GenSwap.q ratR B C D (φ x') (φ y') = x6 at s ⊢
  have s' : x3 = ratR.add (ratR.add (ratR.add x5 x6) (ratR.add x2 x1)) (ratR.neg x4) := by
    rw [← s]
    lib_ring
  rw [s']
  lib_ring

end GenLast
#print axioms GenLast.two
#print axioms GenLast.sum
#print axioms GenLast.join
#print axioms GenLast.cs
#print axioms GenLast.en_s
#print axioms GenLast.en_ad
#print axioms GenLast.en_nn
#print axioms GenLast.en_l
#print axioms GenLast.last
#print axioms GenLast.ex_fin
