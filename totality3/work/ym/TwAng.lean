/-
  ym/TwAng — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 32): the gain and the cost of a change of the
  background, averaged over the directions of the modes.
  x = (x_1, x_2, x_3) stands for the small phases of a mode, e for the change of the background, m = |x|², E = |e|².  In a mode the gain of ym/TwGain has the
  factor m E − (x·e)², the part of e across x, and the cost of ym/TwAdia the factor (x·e)², the part along x; for e along x there is no gain.
    Orb      the sum over the 12 images of x under the cyclic exchanges of the directions and the signs of the last two of them
    avg      **Orb (x·e)² = 4 m E**, one third of 12 m E
    bal      Orb (α (m E − (x·e)²) − β (x·e)²) = (8 α − 4 β) m E
    pos      **so for β ≤ 2 α the gain outweighs the cost in the sum over every orbit**
    shf      (x·e)² for x + y in place of x: s ((x + y)·e)² ≤ (s + s²)(x·e)² + (1 + s)(y·e)²
  By the count by hand α = 3/2 and β = 1/2 (the two polarisations, the constant of ym/TwAdia), in units of |e|²/σ³ and for small phases.  The modes of a
  box with phases are not invariant under these images; the shift y of a mode by the phases is of the relative size 1/j in the shell j, for which shf
  is meant.  That sum is not made here.  Over every (ordered) commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwAdia

namespace TwAng

open YMChain QBinom UVRec GaussLoss

variable {R : Type} (K : DetChain.CRing R)

/-- (x·e)² -/
def ip (e1 e2 e3 x y z : R) : R := K.mul (K.add (K.mul x e1) (K.add (K.mul y e2) (K.mul z e3))) (K.add (K.mul x e1) (K.add (K.mul y e2) (K.mul z e3)))
/-- |x|² -/
def sq3 (x y z : R) : R := K.add (K.mul x x) (K.add (K.mul y y) (K.mul z z))

/-- the four signs -/
def sg (F : R → R → R → R) (x y z : R) : R := K.add (K.add (F x y z) (F x (K.neg y) z)) (K.add (F x y (K.neg z)) (F x (K.neg y) (K.neg z)))
/-- the twelve images -/
def Orb (F : R → R → R → R) (x y z : R) : R := K.add (sg K F x y z) (K.add (sg K F y z x) (sg K F z x y))

variable (e1 e2 e3 x y z : R)

theorem sg4 : sg K (ip K e1 e2 e3) x y z = K.mul (fo K) (K.add (K.mul (K.mul x x) (K.mul e1 e1)) (K.add (K.mul (K.mul y y) (K.mul e2 e2)) (K.mul (K.mul z z) (K.mul e3 e3)))) := by
  unfold sg ip fo tw
  lib_ring

/-- **the average over the directions** -/
theorem avg : Orb K (ip K e1 e2 e3) x y z = K.mul (fo K) (K.mul (sq3 K x y z) (sq3 K e1 e2 e3)) := by
  unfold Orb
  rw [sg4, sg4, sg4]
  unfold sq3
  generalize fo K = f
  lib_ring

variable (α β : R)

/-- the gain minus the cost in one mode -/
def nt (x y z : R) : R := K.add (K.mul α (K.add (K.mul (sq3 K x y z) (sq3 K e1 e2 e3)) (K.neg (ip K e1 e2 e3 x y z)))) (K.neg (K.mul β (ip K e1 e2 e3 x y z)))

theorem sg_nt : sg K (nt K e1 e2 e3 α β) x y z = K.add (K.mul (fo K) (K.mul α (K.mul (sq3 K x y z) (sq3 K e1 e2 e3)))) (K.neg (K.mul (K.add α β) (sg K (ip K e1 e2 e3) x y z))) := by
  have a : ∀ y z, sq3 K x (K.neg y) z = sq3 K x y z := fun y z => by
    unfold sq3
    lib_ring
  have b : ∀ y z, sq3 K x y (K.neg z) = sq3 K x y z := fun y z => by
    unfold sq3
    lib_ring
  unfold sg nt
  rw [b (K.neg y) z, a, b]
  generalize sq3 K x y z = m
  generalize sq3 K e1 e2 e3 = E
  generalize ip K e1 e2 e3 x y z = p1
  generalize ip K e1 e2 e3 x (K.neg y) z = p2
  generalize ip K e1 e2 e3 x y (K.neg z) = p3
  generalize ip K e1 e2 e3 x (K.neg y) (K.neg z) = p4
  unfold fo tw
  lib_ring

/-- **the balance over an orbit** -/
theorem bal : Orb K (nt K e1 e2 e3 α β) x y z = K.mul (K.mul (fo K) (K.add (K.add α α) (K.neg β))) (K.mul (sq3 K x y z) (sq3 K e1 e2 e3)) := by
  have p := avg K e1 e2 e3 x y z
  unfold Orb at p
  unfold Orb
  rw [sg_nt, sg_nt, sg_nt]
  have c1 : sq3 K y z x = sq3 K x y z := by
    unfold sq3
    lib_ring
  have c2 : sq3 K z x y = sq3 K x y z := by
    unfold sq3
    lib_ring
  rw [c1, c2]
  revert p
  generalize sg K (ip K e1 e2 e3) x y z = q1
  generalize sg K (ip K e1 e2 e3) y z x = q2
  generalize sg K (ip K e1 e2 e3) z x y = q3
  generalize K.mul (sq3 K x y z) (sq3 K e1 e2 e3) = M
  generalize fo K = f
  intro p
  have e : K.add (K.add (K.mul f (K.mul α M)) (K.neg (K.mul (K.add α β) q1))) (K.add (K.add (K.mul f (K.mul α M)) (K.neg (K.mul (K.add α β) q2)))
        (K.add (K.mul f (K.mul α M)) (K.neg (K.mul (K.add α β) q3)))) =
      K.add (K.mul f (K.add (K.mul α M) (K.add (K.mul α M) (K.mul α M)))) (K.neg (K.mul (K.add α β) (K.add q1 (K.add q2 q3)))) := by lib_ring
  rw [e, p]
  lib_ring

variable (O : ORing K)

/-- **the gain outweighs the cost** -/
theorem pos (h1 : O.le K.zero K.one) (h : O.le β (K.add α α)) : O.le K.zero (Orb K (nt K e1 e2 e3 α β) x y z) := by
  rw [bal]
  have n : ∀ a b c : R, O.le K.zero (sq3 K a b c) := fun a b c => nn_add K O _ _ (TwistGap.sq0 K O a) (nn_add K O _ _ (TwistGap.sq0 K O b) (TwistGap.sq0 K O c))
  exact O.mul_nonneg _ _ (O.mul_nonneg _ _ (nn_add K O _ _ (nn_add K O _ _ h1 h1) (nn_add K O _ _ h1 h1)) (to_sub K O _ _ h)) (O.mul_nonneg _ _ (n _ _ _) (n _ _ _))

/-- **a shifted mode** -/
theorem shf (s y1 y2 y3 : R) : O.le (K.mul s (ip K e1 e2 e3 (K.add x y1) (K.add y y2) (K.add z y3)))
    (K.add (K.mul (K.add s (K.mul s s)) (ip K e1 e2 e3 x y z)) (K.mul (K.add K.one s) (ip K e1 e2 e3 y1 y2 y3))) := by
  have e : ip K e1 e2 e3 (K.add x y1) (K.add y y2) (K.add z y3) = K.mul (K.add (K.add (K.mul x e1) (K.add (K.mul y e2) (K.mul z e3))) (K.add (K.mul y1 e1) (K.add (K.mul y2 e2) (K.mul y3 e3))))
      (K.add (K.add (K.mul x e1) (K.add (K.mul y e2) (K.mul z e3))) (K.add (K.mul y1 e1) (K.add (K.mul y2 e2) (K.mul y3 e3)))) := by
    unfold ip
    lib_ring
  rw [e]
  unfold ip
  generalize K.add (K.mul x e1) (K.add (K.mul y e2) (K.mul z e3)) = a
  generalize K.add (K.mul y1 e1) (K.add (K.mul y2 e2) (K.mul y3 e3)) = b
  exact of_cert K O _ _ _ (TwistGap.sq0 K O (K.add (K.mul s a) (K.neg b))) (by lib_ring)

end TwAng
#print axioms TwAng.sg4
#print axioms TwAng.avg
#print axioms TwAng.sg_nt
#print axioms TwAng.bal
#print axioms TwAng.pos
#print axioms TwAng.shf
