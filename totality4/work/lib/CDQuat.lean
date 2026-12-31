/-
  lib/CDQuat.lean — T46 shared library (for agent1 T51/G4 quaternion orders, Brandt matrices): the Cayley–Dickson
  double A = O ⊕ O j of a commutative ring O with an involution α ↦ ᾱ, with j² = c (c̄ = c) and j α = ᾱ j:
      (α + βj)(γ + δj) = (αγ + c β δ̄) + (αδ + β γ̄) j
  (agent1 lang/Quat11M is the case O = ℤ[θ], θ² = θ − 3, c = −1.)  Over any DetChain.CRing:
    Inv                 an involution: additive, multiplicative, negation-compatible, of order 2
    qm, qn, qc          product, reduced norm N(α + βj) = αᾱ − c ββ̄, conjugate ᾱ − βj
    sg1, sg2            the involution applied to the two components of a product
    qn_mul              N(xy) = N(x) N(y)
    qm_assoc            (xy)z = x(yz)
    qm_qc               x x̄ = (N(x), 0)
    qn_qc               N(x̄) = N(x)
  Lean 4 core only, proofs by hand (lib_ring on the components, involution pushed through by rw), no axioms.
-/
import lib.RingTac
import lib.IntRing

namespace LibCDQuat
open DetChain LibRing

variable {R : Type} (K : CRing R)

/-- an involution of the commutative ring K -/
structure Inv where
  sg : R → R
  add : ∀ x y, sg (K.add x y) = K.add (sg x) (sg y)
  mul : ∀ x y, sg (K.mul x y) = K.mul (sg x) (sg y)
  neg : ∀ x, sg (K.neg x) = K.neg (sg x)
  inv : ∀ x, sg (sg x) = x

variable {K} (S : Inv K) (c : R)

def qm (x y : R × R) : R × R :=
  (K.add (K.mul x.1 y.1) (K.mul c (K.mul x.2 (S.sg y.2))), K.add (K.mul x.1 y.2) (K.mul x.2 (S.sg y.1)))

def qn (x : R × R) : R := K.add (K.mul x.1 (S.sg x.1)) (K.neg (K.mul c (K.mul x.2 (S.sg x.2))))

def qc (x : R × R) : R × R := (S.sg x.1, K.neg x.2)

theorem sg1 (hc : S.sg c = c) (a b d e : R) :
    S.sg (K.add (K.mul a b) (K.mul c (K.mul d (S.sg e)))) = K.add (K.mul (S.sg a) (S.sg b)) (K.mul c (K.mul (S.sg d) e)) := by
  rw [S.add, S.mul, S.mul, S.mul, hc, S.inv]

theorem sg2 (a b d e : R) :
    S.sg (K.add (K.mul a b) (K.mul d (S.sg e))) = K.add (K.mul (S.sg a) (S.sg b)) (K.mul (S.sg d) e) := by
  rw [S.add, S.mul, S.mul, S.inv]

theorem pair_eq {a b a' b' : R} (h1 : a = a') (h2 : b = b') : (a, b) = (a', b') := by rw [h1, h2]

/-- **The reduced norm is multiplicative.** -/
theorem qn_mul (hc : S.sg c = c) (x y : R × R) : qn S c (qm S c x y) = K.mul (qn S c x) (qn S c y) := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  show K.add (K.mul (K.add (K.mul x1 y1) (K.mul c (K.mul x2 (S.sg y2))))
      (S.sg (K.add (K.mul x1 y1) (K.mul c (K.mul x2 (S.sg y2))))))
    (K.neg (K.mul c (K.mul (K.add (K.mul x1 y2) (K.mul x2 (S.sg y1))) (S.sg (K.add (K.mul x1 y2) (K.mul x2 (S.sg y1)))))))
    = K.mul (K.add (K.mul x1 (S.sg x1)) (K.neg (K.mul c (K.mul x2 (S.sg x2)))))
        (K.add (K.mul y1 (S.sg y1)) (K.neg (K.mul c (K.mul y2 (S.sg y2)))))
  rw [sg1 S c hc, sg2 S]
  generalize S.sg x1 = sx1
  generalize S.sg x2 = sx2
  generalize S.sg y1 = sy1
  generalize S.sg y2 = sy2
  lib_ring

/-- **Associativity.** -/
theorem qm_assoc (hc : S.sg c = c) (x y z : R × R) : qm S c (qm S c x y) z = qm S c x (qm S c y z) := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  obtain ⟨z1, z2⟩ := z
  show (K.add (K.mul (K.add (K.mul x1 y1) (K.mul c (K.mul x2 (S.sg y2)))) z1)
          (K.mul c (K.mul (K.add (K.mul x1 y2) (K.mul x2 (S.sg y1))) (S.sg z2))),
        K.add (K.mul (K.add (K.mul x1 y1) (K.mul c (K.mul x2 (S.sg y2)))) z2)
          (K.mul (K.add (K.mul x1 y2) (K.mul x2 (S.sg y1))) (S.sg z1)))
      = (K.add (K.mul x1 (K.add (K.mul y1 z1) (K.mul c (K.mul y2 (S.sg z2)))))
          (K.mul c (K.mul x2 (S.sg (K.add (K.mul y1 z2) (K.mul y2 (S.sg z1)))))),
        K.add (K.mul x1 (K.add (K.mul y1 z2) (K.mul y2 (S.sg z1))))
          (K.mul x2 (S.sg (K.add (K.mul y1 z1) (K.mul c (K.mul y2 (S.sg z2)))))))
  rw [sg1 S c hc, sg2 S]
  generalize S.sg y1 = sy1
  generalize S.sg y2 = sy2
  generalize S.sg z1 = sz1
  generalize S.sg z2 = sz2
  exact pair_eq (by lib_ring) (by lib_ring)

/-- **x x̄ = N(x).** -/
theorem qm_qc (x : R × R) : qm S c x (qc S x) = (qn S c x, K.zero) := by
  obtain ⟨x1, x2⟩ := x
  show (K.add (K.mul x1 (S.sg x1)) (K.mul c (K.mul x2 (S.sg (K.neg x2)))),
        K.add (K.mul x1 (K.neg x2)) (K.mul x2 (S.sg (S.sg x1))))
      = (K.add (K.mul x1 (S.sg x1)) (K.neg (K.mul c (K.mul x2 (S.sg x2)))), K.zero)
  rw [S.neg, S.inv]
  generalize S.sg x1 = sx1
  generalize S.sg x2 = sx2
  exact pair_eq (by lib_ring) (by lib_ring)

/-- **N(x̄) = N(x).** -/
theorem qn_qc (x : R × R) : qn S c (qc S x) = qn S c x := by
  obtain ⟨x1, x2⟩ := x
  show K.add (K.mul (S.sg x1) (S.sg (S.sg x1))) (K.neg (K.mul c (K.mul (K.neg x2) (S.sg (K.neg x2)))))
      = K.add (K.mul x1 (S.sg x1)) (K.neg (K.mul c (K.mul x2 (S.sg x2))))
  rw [S.inv, S.neg]
  generalize S.sg x1 = sx1
  generalize S.sg x2 = sx2
  lib_ring

end LibCDQuat

#print axioms LibCDQuat.sg1
#print axioms LibCDQuat.pair_eq
#print axioms LibCDQuat.qn_mul
#print axioms LibCDQuat.qm_assoc
#print axioms LibCDQuat.qm_qc
#print axioms LibCDQuat.qn_qc

#print axioms LibCDQuat.sg2
