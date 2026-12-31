/-
  ym/TwHops — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 78): the shift of the background in n steps, with two
  copies of the integral.
  q_j is the exponent for the background j b / n and Z_j = I(E(q_j)).
    cg, it2  an integral of two variables is an integral in the sense of ym/TwEven.Itg
    dbl      **the bound of the means of ym/TwPara for two copies, x with q_{j+2} and y with q_j, gives Z_{j+2} Z_j ≥ E(m) Z_{j+1}²**; the symmetry is the
             exchange of x and y, so the background need not be 0, and the part of first order is a difference between the two copies
    rat      Z_{j+2} Z_j ≥ E(−d) Z_{j+1}² for all j and Z_1² ≥ E(−d) Z_0² give Z_{j+1}² ≥ E(−(2 j + 1) d) Z_j²
    all      **and Z_n² ≥ E(−n² d) Z_0²**
  Reason for the steps: in ym/TwPara the mean of u² contains the square of the mean of u, which grows with the side of the box (numerics in
  cert/clay/secdiff_mode.py); for one step of n the means of first order are smaller by n^-2 and those of u² by n^-4, so the sum over the steps keeps the
  former and loses the latter.  That the bounds hold with n² d bounded for the action of the box is a HYPOTHESIS here and OPEN.
  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwPara

namespace TwHops

open YMChain QBinom UVRec GaussLoss
open SU2Char (cN)
open TwEven (Itg)
open TwPara (ParaMean)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)
variable (E : R → R) (Ea : ∀ a b, E (K.add a b) = K.mul (E a) (E b)) (E0 : E K.zero = K.one) (E1 : ∀ a, O.le (K.add K.one a) (E a)) (En : ∀ a, O.le K.zero (E a))
  (E2 : ∀ a, O.le (K.add (tw K) (K.mul a a)) (K.add (E a) (E (K.neg a))))

theorem cg {X : Type} {I : (X → R) → R} (hI : Itg K O X I) (f g : X → R) (h : ∀ x, f x = g x) : I f = I g :=
  O.le_antisymm _ _ (hI.mo _ _ (fun x => R2aAbs.leq K O _ _ (h x))) (hI.mo _ _ (fun x => R2aAbs.leq K O _ _ (h x).symm))

/-- the integral of two copies -/
def I2 {X : Type} (I : (X → R) → R) (F : X × X → R) : R := I (fun x => I (fun y => F (x, y)))

theorem it2 {X : Type} {I : (X → R) → R} (hI : Itg K O X I) : Itg K O (X × X) (I2 I) where
  ad := fun f g => by
    unfold I2
    exact (cg K O hI _ _ (fun x => hI.ad _ _)).trans (hI.ad _ _)
  mo := fun f g h => hI.mo _ _ (fun x => hI.mo _ _ (fun y => h (x, y)))
  ml := fun c f => by
    unfold I2
    exact (cg K O hI _ _ (fun x => hI.ml _ _)).trans (hI.ml _ _)

include Ea in
theorem fac {X : Type} {I : (X → R) → R} (hI : Itg K O X I) (p q : X → R) : I2 I (fun z => E (K.add (p z.1) (q z.2))) = K.mul (I (fun x => E (p x))) (I (fun x => E (q x))) := by
  unfold I2
  have a : ∀ x, I (fun y => E (K.add (p x) (q y))) = K.mul (I (fun y => E (q y))) (E (p x)) := fun x =>
    (cg K O hI _ _ (fun y => Ea (p x) (q y))).trans ((hI.ml _ _).trans (K.mul_comm _ _))
  exact (cg K O hI _ _ a).trans ((hI.ml _ _).trans (K.mul_comm _ _))

include Ea E0 E1 En E2 in
/-- **two copies** -/
theorem dbl {X : Type} {I : (X → R) → R} (hI : Itg K O X I) (fub : ∀ F : X × X → R, I2 I (fun z => F (z.2, z.1)) = I2 I F) (half : R) (q0 q1 q2 : X → R) (m : R)
    (h1 : O.le K.zero K.one) (h0 : O.le K.zero half) (hh : K.mul (tw K) half = K.one)
    (h : ParaMean K O E half (fun z : X × X => K.add (q0 z.1) (q0 z.2)) (fun z => K.add (q1 z.1) (q2 z.2)) (fun z => K.add (q1 z.2) (q2 z.1)) (I2 I) m) :
    O.le (K.mul (E m) (K.mul (I (fun x => E (q0 x))) (I (fun x => E (q0 x))))) (K.mul (I (fun x => E (q1 x))) (I (fun x => E (q2 x)))) := by
  have a := TwPara.para K O E Ea E0 E1 En E2 half (fun z : X × X => K.add (q0 z.1) (q0 z.2)) (fun z => K.add (q1 z.1) (q2 z.2)) (fun z => K.add (q1 z.2) (q2 z.1))
    (it2 K O hI) (fun z => (z.2, z.1)) fub (fun _ => rfl) m h1 h0 hh h
  rw [fac K O E Ea hI q0 q0, fac K O E Ea hI q1 q2] at a
  exact a

section
variable (Z i : Nat → R) (d : R) (Z0 : ∀ j, O.le K.zero (Z j)) (i0 : ∀ j, O.le K.zero (i j)) (hi : ∀ j, K.mul (i j) (Z j) = K.one)
  (hs : ∀ j, O.le (K.mul (E (K.neg d)) (K.mul (Z (j + 1)) (Z (j + 1)))) (K.mul (Z (j + 2)) (Z j)))
  (hz : O.le (K.mul (E (K.neg d)) (K.mul (Z 0) (Z 0))) (K.mul (Z 1) (Z 1)))

/-- (2 j + 1) d -/
def od (j : Nat) : R := K.mul (K.add (K.mul (tw K) (cN K j)) K.one) d

include Ea En Z0 i0 hi hs hz in
/-- **the ratio of neighbours** -/
theorem rat : ∀ j, O.le (K.mul (E (K.neg (od K d j))) (K.mul (Z j) (Z j))) (K.mul (Z (j + 1)) (Z (j + 1)))
  | 0 => by
    have e : K.neg (od K d 0) = K.neg d := by
      show K.neg (K.mul (K.add (K.mul (tw K) K.zero) K.one) d) = K.neg d
      generalize tw K = t
      lib_ring
    rw [e]
    exact hz
  | j + 1 => by
    have r := rat j
    have s := hs j
    have x0 : O.le K.zero (K.mul (E (K.neg d)) (K.mul (Z (j + 1)) (Z (j + 1)))) := O.mul_nonneg _ _ (En _) (O.mul_nonneg _ _ (Z0 _) (Z0 _))
    have q := TwGroup.mul2 K O _ _ _ _ x0 x0 s s
    have c := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (En (K.neg d)) (En (K.neg d))) (O.mul_nonneg _ _ (Z0 (j + 1)) (Z0 (j + 1)))) (to_sub K O _ _ r)
    have p := O.mul_nonneg _ _ (O.mul_nonneg _ _ (i0 j) (i0 j)) (nn_add K O _ _ (to_sub K O _ _ q) c)
    have e : E (K.neg (od K d (j + 1))) = K.mul (K.mul (E (K.neg d)) (E (K.neg d))) (E (K.neg (od K d j))) := by
      rw [← Ea, ← Ea]
      refine congrArg E ?_
      show K.neg (K.mul (K.add (K.mul (tw K) (K.add K.one (cN K j))) K.one) d) = K.add (K.add (K.neg d) (K.neg d)) (K.neg (K.mul (K.add (K.mul (tw K) (cN K j)) K.one) d))
      generalize cN K j = n
      unfold tw
      lib_ring
    rw [e]
    refine of_cert K O _ _ _ p ?_
    have g := hi j
    revert g
    generalize E (K.neg (od K d j)) = w
    generalize E (K.neg d) = v
    generalize Z (j + 2) = z2
    generalize Z (j + 1) = z1
    generalize Z j = z0
    generalize i j = k
    intro g
    have f : K.mul (K.mul k k) (K.add (K.add (K.mul (K.mul z2 z0) (K.mul z2 z0)) (K.neg (K.mul (K.mul v (K.mul z1 z1)) (K.mul v (K.mul z1 z1)))))
        (K.mul (K.mul (K.mul v v) (K.mul z1 z1)) (K.add (K.mul z1 z1) (K.neg (K.mul w (K.mul z0 z0)))))) =
        K.mul (K.mul (K.mul k z0) (K.mul k z0)) (K.add (K.mul z2 z2) (K.neg (K.mul (K.mul (K.mul v v) w) (K.mul z1 z1)))) := by lib_ring
    rw [f, g]
    lib_ring

include Ea E0 En Z0 i0 hi hs hz in
/-- **all steps** -/
theorem all : ∀ n, O.le (K.mul (E (K.neg (K.mul (K.mul (cN K n) (cN K n)) d))) (K.mul (Z 0) (Z 0))) (K.mul (Z n) (Z n))
  | 0 => by
    have e : K.neg (K.mul (K.mul (cN K 0) (cN K 0)) d) = K.zero := by
      show K.neg (K.mul (K.mul K.zero K.zero) d) = K.zero
      lib_ring
    rw [e, E0]
    exact R2aAbs.leq K O _ _ (K.one_mul _)
  | n + 1 => by
    have r := rat K O E Ea En Z i d Z0 i0 hi hs hz n
    have a := O.mul_nonneg _ _ (En (K.neg (od K d n))) (to_sub K O _ _ (all n))
    have e : E (K.neg (K.mul (K.mul (cN K (n + 1)) (cN K (n + 1))) d)) = K.mul (E (K.neg (od K d n))) (E (K.neg (K.mul (K.mul (cN K n) (cN K n)) d))) := by
      rw [← Ea]
      refine congrArg E ?_
      show K.neg (K.mul (K.mul (K.add K.one (cN K n)) (K.add K.one (cN K n))) d) = K.add (K.neg (K.mul (K.add (K.mul (tw K) (cN K n)) K.one) d)) (K.neg (K.mul (K.mul (cN K n) (cN K n)) d))
      generalize cN K n = k
      unfold tw
      lib_ring
    rw [e]
    refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ r) a) ?_
    generalize E (K.neg (od K d n)) = w
    generalize E (K.neg (K.mul (K.mul (cN K n) (cN K n)) d)) = v
    generalize Z (n + 1) = z1
    generalize Z n = z
    generalize Z 0 = z0
    lib_ring
end

end TwHops
#print axioms TwHops.cg
#print axioms TwHops.it2
#print axioms TwHops.fac
#print axioms TwHops.dbl
#print axioms TwHops.rat
#print axioms TwHops.all
