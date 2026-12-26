/-
  ym/FoldForm — T45, CL1-b3, step 3, second part: a sum of squares on the doubled box splits into 16 boxes with signs.
  For a function on the box with sides 2a, 2b, 2c, 2d and a sign s for a direction, the folded function is E(x) + s E(x + a).  If E is
  periodic with period 2a, the folded function changes by the sign s round the small box, and folding commutes with every difference
  operator.  So the quadratic form of the fluctuations on the doubled box is, up to the factor 16, the sum of the forms on the small box
  with the 16 choices of boundary signs; no eigenvalues and no determinants are used.
    fold1       2 Σ_{x < 2n} e(x)² = Σ_{x < n} (e(x) + e(x+n))² + Σ_{x < n} (e(x) − e(x+n))²  (in every direction: dx, dy, dz, dw)
    fold16      **16 V(2a, 2b, 2c, 2d; E) = Σ over the 16 signs of V(a, b, c, d; folded E)**
    fold_per    the folded function has the boundary sign s
    fold_diff   folding commutes with differences
    gap16       **a lower bound of the form on the small box for all 16 signs passes to the doubled box with the same constant**
  Lean 4 core only, no axioms.
-/
import ym.UVRec
import ym.ExpProdE
import ym.B2Box

namespace FoldForm

open YMChain UVRec
open ExpProdE (sumR)

variable {R : Type} (K : DetChain.CRing R)

/-! ## sums -/

theorem s_ext (f g : Nat → R) (h : ∀ x, f x = g x) (n : Nat) : sumR K f n = sumR K g n := ExpProdE.sumR_ext K f g h n
theorem s_add (f g : Nat → R) (n : Nat) : sumR K (fun x => K.add (f x) (g x)) n = K.add (sumR K f n) (sumR K g n) := ExpProdE.sumR_add K f g n
theorem s_app (f : Nat → R) (n m : Nat) : sumR K f (n + m) = K.add (sumR K f n) (sumR K (fun x => f (x + n)) m) := ExpProdE.sumR_append K f n m

/-- twice -/
def tw (x : R) : R := K.add x x
/-- the sum over the two signs -/
def pm (F : R → R) : R := K.add (F K.one) (F (K.neg K.one))

theorem s_tw (f : Nat → R) (n : Nat) : sumR K (fun x => tw K (f x)) n = tw K (sumR K f n) := s_add K f f n
theorem s_pm (f : R → Nat → R) (n : Nat) : sumR K (fun x => pm K (fun s => f s x)) n = pm K (fun s => sumR K (f s) n) := s_add K _ _ n

theorem pm_ext (F G : R → R) (h : ∀ s, F s = G s) : pm K F = pm K G := by
  unfold pm
  rw [h, h]

theorem pm_tw (F : R → R) : pm K (fun s => tw K (F s)) = tw K (pm K F) := by
  dsimp only [pm, tw]
  generalize F K.one = a
  generalize F (K.neg K.one) = b
  lib_ring

/-! ## sums of squares in one to four directions -/

def V1 (d : Nat) (e : Nat → R) : R := sumR K (fun w => K.mul (e w) (e w)) d
def V2 (c d : Nat) (e : Nat → Nat → R) : R := sumR K (fun z => V1 K d (e z)) c
def V3 (b c d : Nat) (e : Nat → Nat → Nat → R) : R := sumR K (fun y => V2 K c d (e y)) b
def V4 (a b c d : Nat) (e : Nat → Nat → Nat → Nat → R) : R := sumR K (fun x => V3 K b c d (e x)) a

/-- u + s v -/
def mx (s u v : R) : R := K.add u (K.mul s v)

theorem p0 (u v : R) : tw K (K.add (K.mul u u) (K.mul v v)) = pm K (fun s => K.mul (mx K s u v) (mx K s u v)) := by
  dsimp only [tw, pm, mx]
  lib_ring

theorem p1 (d : Nat) (u v : Nat → R) : tw K (K.add (V1 K d u) (V1 K d v)) = pm K (fun s => V1 K d (fun w => mx K s (u w) (v w))) := by
  unfold V1
  rw [← s_add, ← s_tw]
  exact (s_ext K _ _ (fun w => p0 K (u w) (v w)) d).trans (s_pm K _ d)

theorem p2 (c d : Nat) (u v : Nat → Nat → R) : tw K (K.add (V2 K c d u) (V2 K c d v)) = pm K (fun s => V2 K c d (fun z w => mx K s (u z w) (v z w))) := by
  unfold V2
  rw [← s_add, ← s_tw]
  exact (s_ext K _ _ (fun z => p1 K d (u z) (v z)) c).trans (s_pm K (fun s z => V1 K d (fun w => mx K s (u z w) (v z w))) c)

theorem p3 (b c d : Nat) (u v : Nat → Nat → Nat → R) : tw K (K.add (V3 K b c d u) (V3 K b c d v)) = pm K (fun s => V3 K b c d (fun y z w => mx K s (u y z w) (v y z w))) := by
  unfold V3
  rw [← s_add, ← s_tw]
  exact (s_ext K _ _ (fun y => p2 K c d (u y) (v y)) b).trans (s_pm K (fun s y => V2 K c d (fun z w => mx K s (u y z w) (v y z w))) b)

/-- the sum over a doubled side -/
theorem s_dbl (f : Nat → R) (n : Nat) : tw K (sumR K f (n + n)) = sumR K (fun x => tw K (K.add (f x) (f (x + n)))) n := by
  rw [s_app, ← s_add, s_tw]

/-! ## folding in the four directions -/

abbrev F4 (R : Type) := Nat → Nat → Nat → Nat → R

def fx (a : Nat) (s : R) (e : F4 R) : F4 R := fun x y z w => mx K s (e x y z w) (e (x + a) y z w)
def fy (b : Nat) (s : R) (e : F4 R) : F4 R := fun x y z w => mx K s (e x y z w) (e x (y + b) z w)
def fz (c : Nat) (s : R) (e : F4 R) : F4 R := fun x y z w => mx K s (e x y z w) (e x y (z + c) w)
def fw (d : Nat) (s : R) (e : F4 R) : F4 R := fun x y z w => mx K s (e x y z w) (e x y z (w + d))

theorem fold1 (n : Nat) (e : Nat → R) : tw K (V1 K (n + n) e) = pm K (fun s => V1 K n (fun w => mx K s (e w) (e (w + n)))) := by
  unfold V1
  rw [s_dbl]
  exact (s_ext K _ _ (fun w => p0 K (e w) (e (w + n))) n).trans (s_pm K _ n)

theorem dx (a b c d : Nat) (e : F4 R) : tw K (V4 K (a + a) b c d e) = pm K (fun s => V4 K a b c d (fx K a s e)) := by
  unfold V4
  rw [s_dbl]
  exact (s_ext K _ _ (fun x => p3 K b c d (e x) (e (x + a))) a).trans (s_pm K (fun s x => V3 K b c d (fx K a s e x)) a)

theorem dy (a b c d : Nat) (e : F4 R) : tw K (V4 K a (b + b) c d e) = pm K (fun s => V4 K a b c d (fy K b s e)) := by
  unfold V4
  rw [← s_tw]
  refine (s_ext K _ _ (fun x => ?_) a).trans (s_pm K (fun s x => V3 K b c d (fy K b s e x)) a)
  unfold V3
  rw [s_dbl]
  exact (s_ext K _ _ (fun y => p2 K c d (e x y) (e x (y + b))) b).trans (s_pm K (fun s y => V2 K c d (fy K b s e x y)) b)

theorem dz (a b c d : Nat) (e : F4 R) : tw K (V4 K a b (c + c) d e) = pm K (fun s => V4 K a b c d (fz K c s e)) := by
  unfold V4
  rw [← s_tw]
  refine (s_ext K _ _ (fun x => ?_) a).trans (s_pm K (fun s x => V3 K b c d (fz K c s e x)) a)
  unfold V3
  rw [← s_tw]
  refine (s_ext K _ _ (fun y => ?_) b).trans (s_pm K (fun s y => V2 K c d (fz K c s e x y)) b)
  unfold V2
  rw [s_dbl]
  exact (s_ext K _ _ (fun z => p1 K d (e x y z) (e x y (z + c))) c).trans (s_pm K (fun s z => V1 K d (fz K c s e x y z)) c)

theorem dw (a b c d : Nat) (e : F4 R) : tw K (V4 K a b c (d + d) e) = pm K (fun s => V4 K a b c d (fw K d s e)) := by
  unfold V4
  rw [← s_tw]
  refine (s_ext K _ _ (fun x => ?_) a).trans (s_pm K (fun s x => V3 K b c d (fw K d s e x)) a)
  unfold V3
  rw [← s_tw]
  refine (s_ext K _ _ (fun y => ?_) b).trans (s_pm K (fun s y => V2 K c d (fw K d s e x y)) b)
  unfold V2
  rw [← s_tw]
  exact (s_ext K _ _ (fun z => fold1 K d (e x y z)) c).trans (s_pm K (fun s z => V1 K d (fw K d s e x y z)) c)

/-- folded in all four directions -/
def ff (a b c d : Nat) (s t u v : R) (e : F4 R) : F4 R := fw K d v (fz K c u (fy K b t (fx K a s e)))

/-- sixteen times -/
def t16 (x : R) : R := tw K (tw K (tw K (tw K x)))
/-- the sum over the 16 choices of signs -/
def p16 (F : R → R → R → R → R) : R := pm K (fun s => pm K (fun t => pm K (fun u => pm K (fun v => F s t u v))))

/-- **the doubled box is the sum over the 16 boundary signs** -/
theorem fold16 (a b c d : Nat) (e : F4 R) :
    t16 K (V4 K (a + a) (b + b) (c + c) (d + d) e) = p16 K (fun s t u v => V4 K a b c d (ff K a b c d s t u v e)) := by
  unfold t16 p16
  rw [dx, ← pm_tw, ← pm_tw, ← pm_tw]
  refine pm_ext K _ _ (fun s => ?_)
  rw [dy, ← pm_tw, ← pm_tw]
  refine pm_ext K _ _ (fun t => ?_)
  rw [dz, ← pm_tw]
  refine pm_ext K _ _ (fun u => ?_)
  exact dw K a b c d _

/-- **the boundary sign of the folded function** -/
theorem fold_per (a : Nat) (s : R) (hs : K.mul s s = K.one) (e : F4 R) (h : ∀ x y z w, e (x + a + a) y z w = e x y z w) (x y z w : Nat) :
    fx K a s e (x + a) y z w = K.mul s (fx K a s e x y z w) := by
  show K.add (e (x + a) y z w) (K.mul s (e (x + a + a) y z w)) = K.mul s (K.add (e x y z w) (K.mul s (e (x + a) y z w)))
  rw [h]
  have q : K.mul s (K.mul s (e (x + a) y z w)) = e (x + a) y z w := by rw [← K.mul_assoc, hs, K.one_mul]
  have r : K.mul s (K.add (e x y z w) (K.mul s (e (x + a) y z w))) = K.add (K.mul s (e x y z w)) (K.mul s (K.mul s (e (x + a) y z w))) := by lib_ring
  rw [r, q]
  exact K.add_comm _ _

/-- **folding commutes with differences**, here for two arbitrary functions, one of them a shift of the other -/
theorem fold_diff (a b c d : Nat) (s t u v : R) (e e' : F4 R) (x y z w : Nat) :
    ff K a b c d s t u v (fun x y z w => K.add (e' x y z w) (K.neg (e x y z w))) x y z w
      = K.add (ff K a b c d s t u v e' x y z w) (K.neg (ff K a b c d s t u v e x y z w)) := by
  have h : ∀ (r p p' q q' : R), mx K r (K.add p' (K.neg p)) (K.add q' (K.neg q)) = K.add (mx K r p' q') (K.neg (mx K r p q)) := fun r p p' q q' => by
    unfold mx
    lib_ring
  unfold ff fw fz fy fx
  repeat rw [h]

/-! ## lower bounds -/

variable (O : ORing K)

theorem pm_nn (F : R → R) (h : ∀ s, (s = K.one ∨ s = K.neg K.one) → O.le K.zero (F s)) : O.le K.zero (pm K F) :=
  nn_add K O _ _ (h _ (Or.inl rfl)) (h _ (Or.inr rfl))

theorem p16_sub (F G : R → R → R → R → R) : K.add (p16 K F) (K.neg (p16 K G)) = p16 K (fun s t u v => K.add (F s t u v) (K.neg (G s t u v))) := by
  have h : ∀ A B : R → R, K.add (pm K A) (K.neg (pm K B)) = pm K (fun s => K.add (A s) (K.neg (B s))) := fun A B => by
    dsimp only [pm]
    generalize A K.one = a
    generalize A (K.neg K.one) = b
    generalize B K.one = c
    generalize B (K.neg K.one) = d
    lib_ring
  unfold p16
  rw [h]
  refine pm_ext K _ _ (fun s => ?_)
  rw [h]
  refine pm_ext K _ _ (fun t => ?_)
  rw [h]
  exact pm_ext K _ _ (fun u => h _ _)

theorem p16_add (F G : R → R → R → R → R) : K.add (p16 K F) (p16 K G) = p16 K (fun s t u v => K.add (F s t u v) (G s t u v)) := by
  have h : ∀ A B : R → R, K.add (pm K A) (pm K B) = pm K (fun s => K.add (A s) (B s)) := fun A B => by
    dsimp only [pm]
    generalize A K.one = a
    generalize A (K.neg K.one) = b
    generalize B K.one = c
    generalize B (K.neg K.one) = d
    lib_ring
  unfold p16
  rw [h]
  refine pm_ext K _ _ (fun s => ?_)
  rw [h]
  refine pm_ext K _ _ (fun t => ?_)
  rw [h]
  exact pm_ext K _ _ (fun u => h _ _)

theorem p16_mul (c : R) (F : R → R → R → R → R) : K.mul c (p16 K F) = p16 K (fun s t u v => K.mul c (F s t u v)) := by
  have h : ∀ A : R → R, K.mul c (pm K A) = pm K (fun s => K.mul c (A s)) := fun A => by
    dsimp only [pm]
    generalize A K.one = a
    generalize A (K.neg K.one) = b
    lib_ring
  unfold p16
  rw [h]
  refine pm_ext K _ _ (fun s => ?_)
  rw [h]
  refine pm_ext K _ _ (fun t => ?_)
  rw [h]
  exact pm_ext K _ _ (fun u => h _)

theorem t16_cancel (hp : Pos K O (t16 K K.one)) (x : R) (h : O.le K.zero (t16 K x)) : O.le K.zero x := by
  apply B2Box.nn_cancel K O _ _ hp
  refine O.le_trans _ _ _ h (of_cert K O _ _ _ (O.le_refl K.zero) ?_)
  unfold t16 tw
  lib_ring

/-- **a lower bound of the form for all 16 boundary signs passes to the doubled box**; e1, ..., e4 are the four differences of f -/
theorem gap16 (hp : Pos K O (t16 K K.one)) (a b c d : Nat) (q : R) (f e1 e2 e3 e4 : F4 R)
    (h : ∀ s t u v, (s = K.one ∨ s = K.neg K.one) → (t = K.one ∨ t = K.neg K.one) → (u = K.one ∨ u = K.neg K.one) → (v = K.one ∨ v = K.neg K.one) →
      O.le (K.mul q (V4 K a b c d (ff K a b c d s t u v f)))
        (K.add (K.add (V4 K a b c d (ff K a b c d s t u v e1)) (V4 K a b c d (ff K a b c d s t u v e2))) (K.add (V4 K a b c d (ff K a b c d s t u v e3)) (V4 K a b c d (ff K a b c d s t u v e4))))) :
    O.le (K.mul q (V4 K (a + a) (b + b) (c + c) (d + d) f))
      (K.add (K.add (V4 K (a + a) (b + b) (c + c) (d + d) e1) (V4 K (a + a) (b + b) (c + c) (d + d) e2)) (K.add (V4 K (a + a) (b + b) (c + c) (d + d) e3) (V4 K (a + a) (b + b) (c + c) (d + d) e4))) := by
  apply of_sub K O
  apply t16_cancel K O hp
  have e : ∀ x x1 x2 x3 x4 : R, t16 K (K.add (K.add (K.add x1 x2) (K.add x3 x4)) (K.neg (K.mul q x)))
      = K.add (K.add (K.add (t16 K x1) (t16 K x2)) (K.add (t16 K x3) (t16 K x4))) (K.neg (K.mul q (t16 K x))) := fun x x1 x2 x3 x4 => by
    unfold t16 tw
    lib_ring
  rw [e, fold16, fold16, fold16, fold16, fold16, p16_add, p16_add, p16_add, p16_mul, p16_sub]
  exact pm_nn K O _ (fun s hs => pm_nn K O _ (fun t ht => pm_nn K O _ (fun u hu => pm_nn K O _ (fun v hv => to_sub K O _ _ (h s t u v hs ht hu hv)))))

end FoldForm

#print axioms FoldForm.fold1
#print axioms FoldForm.fold16
#print axioms FoldForm.fold_per
#print axioms FoldForm.fold_diff
#print axioms FoldForm.gap16
