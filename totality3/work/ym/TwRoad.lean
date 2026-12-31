/-
  ym/TwRoad — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 90): from the data of the single steps to the overlap
  of the kernel at two points.
  q_j is the exponent for the background j b / n, Z_j = I(E(q_j)).
    Step     the data of one step from q_0 to q_1 and q_2 (ym/TwKeep.hop): two changes of the variables, the constants r_1, r_2 (half the logarithms of the
             ratios of the determinants), the terms v_1, v_2 which are left, a bound m of the means of two copies, and −d ≤ r_1 + r_2 + m
    stp      a Step gives Z_1 Z_2 ≥ E(−d) Z_0²
    road     **a Step at every j with one d, and at 0 with a mirror image q', I(E(q')) = Z_1, give Z_n² ≥ E(−n² d) Z_0²**
    cell     if V(x,y) = Z_n and V(x,x), V(y,y) ≤ Λ Z_0, λ Λ = 1, then **V(x,y)² ≥ λ² E(−n² d) V(x,x) V(y,y)**, the condition of ym/CellLoss
  So for the cells of the holonomies it is enough to have one D such that for every box some n has a Step at every j with n² d ≤ D, and one Λ.  This is the
  open statement Uni.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwWard

namespace TwRoad

open YMChain QBinom UVRec GaussLoss
open SU2Char (cN)
open TwEven (Itg)
open TwPara (ParaMean)
open TwMove (mq Chg)
open TwHops (I2)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)
variable (E : R → R) (Ea : ∀ a b, E (K.add a b) = K.mul (E a) (E b)) (E0 : E K.zero = K.one) (E1 : ∀ a, O.le (K.add K.one a) (E a)) (En : ∀ a, O.le K.zero (E a))
  (E2 : ∀ a, O.le (K.add (tw K) (K.mul a a)) (K.add (E a) (E (K.neg a))))

/-- **the data of one step** -/
def Step {X : Type} (I : (X → R) → R) (half : R) (q0 q1 q2 : X → R) (d : R) : Prop :=
  ∃ (T1 T2 : X → X) (l1 l2 v1 v2 : X → R) (r1 r2 m : R), (Chg K E I T1 l1 ∧ Chg K E I T2 l2) ∧
    ((∀ x, mq K T1 l1 q1 x = K.add r1 (K.add (q0 x) (v1 x))) ∧ (∀ x, mq K T2 l2 q2 x = K.add r2 (K.add (q0 x) (v2 x)))) ∧
    ParaMean K O E half (fun z : X × X => K.add (q0 z.1) (q0 z.2)) (fun z => K.add (K.add (q0 z.1) (v1 z.1)) (K.add (q0 z.2) (v2 z.2)))
      (fun z => K.add (K.add (q0 z.2) (v1 z.2)) (K.add (q0 z.1) (v2 z.1))) (I2 I) m ∧
    O.le (K.neg d) (K.add (K.add r1 r2) m)

/-- **the open statement for one box**: steps with n² d ≤ D -/
def Uni {X : Type} (I : (X → R) → R) (half : R) (q : Nat → X → R) (q' : X → R) (n : Nat) (D : R) : Prop :=
  ∃ d : R, ((∀ j, Step K O E I half (q (j + 1)) (q (j + 2)) (q j) d) ∧ Step K O E I half (q 0) (q 1) q' d) ∧ O.le (K.mul (K.mul (cN K n) (cN K n)) d) D

section
variable {X : Type} {I : (X → R) → R} (hI : Itg K O X I) (fub : ∀ F : X × X → R, I2 I (fun z => F (z.2, z.1)) = I2 I F) (half : R)
  (h1 : O.le K.zero K.one) (h0 : O.le K.zero half) (hh : K.mul (tw K) half = K.one)

include hI in
theorem inn (f : X → R) (h : ∀ x, O.le K.zero (f x)) : O.le K.zero (I f) := by
  have a := hI.mo (fun x => K.mul K.zero (f x)) f (fun x => O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (h x))
  rw [hI.ml] at a
  exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) a

include Ea E0 E1 En E2 hI fub h1 h0 hh in
theorem stp (q0 q1 q2 : X → R) (d : R) (h : Step K O E I half q0 q1 q2 d) :
    O.le (K.mul (E (K.neg d)) (K.mul (I (fun x => E (q0 x))) (I (fun x => E (q0 x))))) (K.mul (I (fun x => E (q1 x))) (I (fun x => E (q2 x)))) := by
  obtain ⟨T1, T2, l1, l2, v1, v2, r1, r2, m, c, g, p, hd⟩ := h
  have a := TwKeep.hop K O E Ea E0 E1 En E2 hI fub half q0 q1 q2 v1 v2 T1 T2 l1 l2 c.1 c.2 r1 r2 m g.1 g.2 h1 h0 hh p
  have b := TwEnds.mon K O E Ea E1 En _ _ hd
  rw [Ea] at b
  have z := inn K O hI (fun x => E (q0 x)) (fun _ => En _)
  refine O.le_trans _ _ _ (of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ z z) (to_sub K O _ _ b)) ?_) a
  generalize I (fun x => E (q0 x)) = y
  lib_ring

include Ea E0 E1 En E2 hI fub h1 h0 hh in
/-- **all steps together** -/
theorem road (q : Nat → X → R) (q' : X → R) (i : Nat → R) (d : R) (i0 : ∀ j, O.le K.zero (i j)) (hi : ∀ j, K.mul (i j) (I (fun x => E (q j x))) = K.one)
    (hq : I (fun x => E (q' x)) = I (fun x => E (q 1 x))) (hs : ∀ j, Step K O E I half (q (j + 1)) (q (j + 2)) (q j) d) (hz : Step K O E I half (q 0) (q 1) q' d) (n : Nat) :
    O.le (K.mul (E (K.neg (K.mul (K.mul (cN K n) (cN K n)) d))) (K.mul (I (fun x => E (q 0 x))) (I (fun x => E (q 0 x))))) (K.mul (I (fun x => E (q n x))) (I (fun x => E (q n x)))) := by
  have b := stp K O E Ea E0 E1 En E2 hI fub half h1 h0 hh (q 0) (q 1) q' d hz
  rw [hq] at b
  exact TwHops.all K O E Ea E0 En (fun j => I (fun x => E (q j x))) i d (fun j => inn K O hI _ (fun _ => En _)) i0 hi
    (fun j => stp K O E Ea E0 E1 En E2 hI fub half h1 h0 hh (q (j + 1)) (q (j + 2)) (q j) d (hs j)) b n

include Ea E0 E1 En E2 hI fub h1 h0 hh in
/-- **the overlap of the kernel** -/
theorem cell (q : Nat → X → R) (q' : X → R) (i : Nat → R) (D : R) (i0 : ∀ j, O.le K.zero (i j)) (hi : ∀ j, K.mul (i j) (I (fun x => E (q j x))) = K.one)
    (hq : I (fun x => E (q' x)) = I (fun x => E (q 1 x))) (n : Nat) (hu : Uni K O E I half q q' n D) (vxy vxx vyy L lam : R) (hv : vxy = I (fun x => E (q n x)))
    (x0 : O.le K.zero vxx) (y0 : O.le K.zero vyy) (hx : O.le vxx (K.mul L (I (fun x => E (q 0 x))))) (hy : O.le vyy (K.mul L (I (fun x => E (q 0 x)))))
    (l0 : O.le K.zero lam) (hl : K.mul lam L = K.one) : O.le (K.mul (K.mul (K.mul lam lam) (E (K.neg D))) (K.mul vxx vyy)) (K.mul vxy vxy) := by
  obtain ⟨d, hs, hd⟩ := hu
  have a := road K O E Ea E0 E1 En E2 hI fub half h1 h0 hh q q' i d i0 hi hq hs.1 hs.2 n
  have b := TwEnds.mon K O E Ea E1 En (K.neg D) (K.neg (K.mul (K.mul (cN K n) (cN K n)) d)) (of_cert K O _ _ _ (to_sub K O _ _ hd) (by lib_ring))
  have z := inn K O hI (fun x => E (q 0 x)) (fun _ => En _)
  have p := TwGroup.mul2 K O _ _ _ _ x0 y0 hx hy
  rw [hv]
  refine O.le_trans _ _ _ ?_ a
  have u := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ l0 l0) (En (K.neg D))) (to_sub K O _ _ p)
  have v := O.mul_nonneg _ _ (O.mul_nonneg _ _ z z) (to_sub K O _ _ b)
  refine of_cert K O _ _ _ (nn_add K O _ _ u v) ?_
  revert hl
  generalize I (fun x => E (q 0 x)) = y
  generalize E (K.neg D) = w
  generalize E (K.neg (K.mul (K.mul (cN K n) (cN K n)) d)) = w'
  intro hl
  have e : K.mul (K.mul (K.mul lam lam) w) (K.add (K.mul (K.mul L y) (K.mul L y)) (K.neg (K.mul vxx vyy))) =
      K.add (K.mul (K.mul (K.mul lam L) (K.mul lam L)) (K.mul w (K.mul y y))) (K.neg (K.mul (K.mul (K.mul lam lam) w) (K.mul vxx vyy))) := by lib_ring
  rw [e, hl]
  lib_ring
end

end TwRoad
#print axioms TwRoad.inn
#print axioms TwRoad.stp
#print axioms TwRoad.road
#print axioms TwRoad.cell
