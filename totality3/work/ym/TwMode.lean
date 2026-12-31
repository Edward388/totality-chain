/-
  ym/TwMode — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 16): the form of a slice in one mode of a flat
  background of one torus.
  In a mode the covariant difference in the direction μ is the multiplication by a complex number d_μ (e^{iφ_μ} − 1), and the curl of a = (a_1, a_2, a_3)
  is d_μ a_ν − d_ν a_μ.  Complex numbers are pairs over a commutative ring, m = |d_1|² + |d_2|² + |d_3|².
    lag      **Σ_{μ<ν} |d_μ a_ν − d_ν a_μ|² + |Σ_μ d̄_μ a_μ|² = m |a|²**
    tra      so the curl of a transverse a (Σ d̄_μ a_μ = 0) is m |a|²
    lon      the curl does not change when d c is added to a
    tim      **|b + d c|² = |b|² + m |c|² for a transverse b**: the time part Σ_μ |a_μ − a'_μ − d_μ κ|² keeps the transverse part apart from
             the longitudinal one, and κ enters the second only
  So for m ≠ 0 the two transverse parts are chains of mass m and the longitudinal part is taken up by the gauge direction κ.  That the
  lattice sum of ym/TwColor is the sum over such modes is not proved here.
  Over every commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwColor

namespace TwMode

open YMChain

variable {R : Type} (K : DetChain.CRing R)

/-- complex numbers -/
structure Cx (R : Type) where
  a : R
  b : R

def cm (x y : Cx R) : Cx R := ⟨K.add (K.mul x.a y.a) (K.neg (K.mul x.b y.b)), K.add (K.mul x.a y.b) (K.mul x.b y.a)⟩
def ca (x y : Cx R) : Cx R := ⟨K.add x.a y.a, K.add x.b y.b⟩
def cn (x : Cx R) : Cx R := ⟨K.neg x.a, K.neg x.b⟩
def cc (x : Cx R) : Cx R := ⟨x.a, K.neg x.b⟩
/-- the square of the absolute value -/
def cq (x : Cx R) : R := K.add (K.mul x.a x.a) (K.mul x.b x.b)
/-- the real part of x ȳ -/
def re (x y : Cx R) : R := K.add (K.mul x.a y.a) (K.mul x.b y.b)

theorem cxe : ∀ x y : Cx R, x.a = y.a → x.b = y.b → x = y
  | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl

theorem cq_m (x y : Cx R) : cq K (cm K (cc K x) y) = K.mul (cq K x) (cq K y) := by
  cases x
  cases y
  dsimp only [cq, cm, cc]
  lib_ring

theorem cq_a (x y : Cx R) : cq K (ca K x y) = K.add (K.add (cq K x) (cq K y)) (K.add (re K x y) (re K x y)) := by
  cases x
  cases y
  dsimp only [cq, ca, re]
  lib_ring

theorem re_a (x y z : Cx R) : re K (ca K x y) z = K.add (re K x z) (re K y z) := by
  cases x
  cases y
  cases z
  dsimp only [ca, re]
  lib_ring

/-- one component of the curl -/
def cu (d d' a a' : Cx R) : Cx R := ca K (cm K d a') (cn K (cm K d' a))

/-- one plaquette direction -/
theorem pair (d d' a a' : Cx R) : K.add (cq K (cu K d d' a a')) (K.add (re K (cm K (cc K d) a) (cm K (cc K d') a')) (re K (cm K (cc K d) a) (cm K (cc K d') a'))) =
    K.add (K.mul (cq K d) (cq K a')) (K.mul (cq K d') (cq K a)) := by
  cases d
  cases d'
  cases a
  cases a'
  dsimp only [cq, cu, ca, cn, cm, cc, re]
  lib_ring

section
variable (d1 d2 d3 a1 a2 a3 : Cx R)

/-- the mass of the mode -/
def ma : R := K.add (cq K d1) (K.add (cq K d2) (cq K d3))
/-- Σ d̄ a -/
def dv : Cx R := ca K (ca K (cm K (cc K d1) a1) (cm K (cc K d2) a2)) (cm K (cc K d3) a3)
/-- the square of the curl -/
def cl : R := K.add (cq K (cu K d1 d2 a1 a2)) (K.add (cq K (cu K d1 d3 a1 a3)) (cq K (cu K d2 d3 a2 a3)))

/-- **the identity of Lagrange for the curl** -/
theorem lag : K.add (cl K d1 d2 d3 a1 a2 a3) (cq K (dv K d1 d2 d3 a1 a2 a3)) = K.mul (ma K d1 d2 d3) (ma K a1 a2 a3) := by
  have p := pair K d1 d2 a1 a2
  have q := pair K d1 d3 a1 a3
  have r := pair K d2 d3 a2 a3
  unfold cl dv ma
  rw [cq_a, cq_a, re_a, cq_m, cq_m, cq_m]
  revert p q r
  generalize cq K (cu K d1 d2 a1 a2) = u
  generalize cq K (cu K d1 d3 a1 a3) = v
  generalize cq K (cu K d2 d3 a2 a3) = w
  generalize re K (cm K (cc K d1) a1) (cm K (cc K d2) a2) = x
  generalize re K (cm K (cc K d1) a1) (cm K (cc K d3) a3) = y
  generalize re K (cm K (cc K d2) a2) (cm K (cc K d3) a3) = z
  generalize cq K d1 = e1
  generalize cq K d2 = e2
  generalize cq K d3 = e3
  generalize cq K a1 = f1
  generalize cq K a2 = f2
  generalize cq K a3 = f3
  intro p q r
  have s : K.add (K.add u (K.add v w)) (K.add (K.add (K.add (K.add (K.mul e1 f1) (K.mul e2 f2)) (K.add x x)) (K.mul e3 f3)) (K.add (K.add y z) (K.add y z))) =
      K.add (K.add (K.add u (K.add x x)) (K.add (K.add v (K.add y y)) (K.add w (K.add z z)))) (K.add (K.mul e1 f1) (K.add (K.mul e2 f2) (K.mul e3 f3))) := by lib_ring
  rw [s, p, q, r]
  lib_ring

/-- **a transverse field** -/
theorem tra (h : dv K d1 d2 d3 a1 a2 a3 = ⟨K.zero, K.zero⟩) : cl K d1 d2 d3 a1 a2 a3 = K.mul (ma K d1 d2 d3) (ma K a1 a2 a3) := by
  rw [← lag K d1 d2 d3 a1 a2 a3, h]
  generalize cl K d1 d2 d3 a1 a2 a3 = x
  dsimp only [cq]
  lib_ring

theorem cu_l (d d' a a' c : Cx R) : cu K d d' (ca K a (cm K d c)) (ca K a' (cm K d' c)) = cu K d d' a a' := by
  cases d
  cases d'
  cases a
  cases a'
  cases c
  apply cxe
  · dsimp only [cu, ca, cn, cm]
    lib_ring
  · dsimp only [cu, ca, cn, cm]
    lib_ring

/-- **the longitudinal part has no curl** -/
theorem lon (c : Cx R) : cl K d1 d2 d3 (ca K a1 (cm K d1 c)) (ca K a2 (cm K d2 c)) (ca K a3 (cm K d3 c)) = cl K d1 d2 d3 a1 a2 a3 := by
  unfold cl
  rw [cu_l, cu_l, cu_l]

theorem sq_l (d b c : Cx R) : cq K (ca K b (cm K d c)) = K.add (K.add (cq K b) (K.mul (cq K d) (cq K c))) (K.add (re K (cm K (cc K d) b) c) (re K (cm K (cc K d) b) c)) := by
  cases d
  cases b
  cases c
  dsimp only [cq, ca, cm, cc, re]
  lib_ring

/-- **the time part** -/
theorem tim (c : Cx R) (h : dv K d1 d2 d3 a1 a2 a3 = ⟨K.zero, K.zero⟩) :
    ma K (ca K a1 (cm K d1 c)) (ca K a2 (cm K d2 c)) (ca K a3 (cm K d3 c)) = K.add (ma K a1 a2 a3) (K.mul (ma K d1 d2 d3) (cq K c)) := by
  have z : K.add (K.add (re K (cm K (cc K d1) a1) c) (re K (cm K (cc K d2) a2) c)) (re K (cm K (cc K d3) a3) c) = K.zero := by
    rw [← re_a, ← re_a]
    show re K (dv K d1 d2 d3 a1 a2 a3) c = K.zero
    rw [h]
    dsimp only [re]
    lib_ring
  unfold ma
  rw [sq_l, sq_l, sq_l]
  revert z
  generalize re K (cm K (cc K d1) a1) c = x
  generalize re K (cm K (cc K d2) a2) c = y
  generalize re K (cm K (cc K d3) a3) c = w
  generalize cq K c = q
  intro z
  have s : ∀ e1 e2 e3 f1 f2 f3 : R, K.add (K.add (K.add f1 (K.mul e1 q)) (K.add x x)) (K.add (K.add (K.add f2 (K.mul e2 q)) (K.add y y)) (K.add (K.add f3 (K.mul e3 q)) (K.add w w))) =
      K.add (K.add (K.add f1 (K.add f2 f3)) (K.mul (K.add e1 (K.add e2 e3)) q)) (K.add (K.add (K.add x y) w) (K.add (K.add x y) w)) := fun e1 e2 e3 f1 f2 f3 => by lib_ring
  rw [s, z]
  lib_ring
end

end TwMode
#print axioms TwMode.cxe
#print axioms TwMode.cq_m
#print axioms TwMode.cq_a
#print axioms TwMode.re_a
#print axioms TwMode.pair
#print axioms TwMode.lag
#print axioms TwMode.tra
#print axioms TwMode.cu_l
#print axioms TwMode.lon
#print axioms TwMode.sq_l
#print axioms TwMode.tim
