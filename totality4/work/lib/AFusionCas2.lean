/-
  lib/AFusionCas2.lean — T46 shared library (for agent3 (fourth moment / Casimir variance of fused heat lists)):
    dc2          (c+1) C(c)²,  C(c) = c(c+2)
    ap_cas2      3 Σ_{l ≤ a} (r+2l+1) C(r+2l)² = (a+1)(a+r+1)(3C(a)² + 3C(a+r)² + 10 C(a)C(a+r))
    fusion_cas2  3 Σ_c N_{a,b}^c (c+1) C(c)² = (a+1)(b+1)(3C(a)² + 3C(b)² + 10 C(a)C(b))     (b = a + r)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AFusionCas
import lib.RingZ

namespace LibAFusionCas2
open LibInt LibASU2Exp LibAFusion LibAFusionAP LibAFusionCas DetChain LibRing

/-- The induction step as a commutative-ring identity (closed by `lib_ringz`; `lib_int` times out on it). -/
theorem step_gen {R0 : Type} (K : DetChain.CRing R0) (A R : R0) : (K.add (K.mul (K.mul (K.add A K.one) (K.add (K.add A R) K.one)) (K.add (K.add (K.mul (castN K 3) (K.mul (K.mul A (K.add A (castN K 2))) (K.mul A (K.add A (castN K 2))))) (K.mul (castN K 3) (K.mul (K.mul (K.add A R) (K.add (K.add A R) (castN K 2))) (K.mul (K.add A R) (K.add (K.add A R) (castN K 2)))))) (K.mul (castN K 10) (K.mul (K.mul A (K.add A (castN K 2))) (K.mul (K.add A R) (K.add (K.add A R) (castN K 2))))))) (K.mul (castN K 3) (K.mul (K.add (K.add R (K.mul (castN K 2) (K.add A K.one))) K.one) (K.mul (K.mul (K.add R (K.mul (castN K 2) (K.add A K.one))) (K.add (K.add R (K.mul (castN K 2) (K.add A K.one))) (castN K 2))) (K.mul (K.add R (K.mul (castN K 2) (K.add A K.one))) (K.add (K.add R (K.mul (castN K 2) (K.add A K.one))) (castN K 2))))))) = (K.mul (K.mul (K.add (K.add A K.one) K.one) (K.add (K.add (K.add A K.one) R) K.one)) (K.add (K.add (K.mul (castN K 3) (K.mul (K.mul (K.add A K.one) (K.add (K.add A K.one) (castN K 2))) (K.mul (K.add A K.one) (K.add (K.add A K.one) (castN K 2))))) (K.mul (castN K 3) (K.mul (K.mul (K.add (K.add A K.one) R) (K.add (K.add (K.add A K.one) R) (castN K 2))) (K.mul (K.add (K.add A K.one) R) (K.add (K.add (K.add A K.one) R) (castN K 2)))))) (K.mul (castN K 10) (K.mul (K.mul (K.add A K.one) (K.add (K.add A K.one) (castN K 2))) (K.mul (K.add (K.add A K.one) R) (K.add (K.add (K.add A K.one) R) (castN K 2))))))) := by
  lib_ringz

theorem step_int (A R : Int) : (A + 1) * (A + R + 1) * (3 * ((A * (A + 2)) * (A * (A + 2))) + 3 * (((A + R) * ((A + R) + 2)) * ((A + R) * ((A + R) + 2))) + 10 * ((A * (A + 2)) * ((A + R) * ((A + R) + 2)))) + 3 * (((R + 2 * (A + 1)) + 1) * (((R + 2 * (A + 1)) * ((R + 2 * (A + 1)) + 2)) * ((R + 2 * (A + 1)) * ((R + 2 * (A + 1)) + 2)))) = ((A + 1) + 1) * ((A + 1) + R + 1) * (3 * (((A + 1) * ((A + 1) + 2)) * ((A + 1) * ((A + 1) + 2))) + 3 * ((((A + 1) + R) * (((A + 1) + R) + 2)) * (((A + 1) + R) * (((A + 1) + R) + 2))) + 10 * (((A + 1) * ((A + 1) + 2)) * (((A + 1) + R) * (((A + 1) + R) + 2)))) :=
  step_gen intR A R

def dc2 (c : Nat) : Int := ((c : Int) + 1) * (cas c * cas c)

def rhs (a b : Nat) : Int := 3 * (cas a * cas a) + 3 * (cas b * cas b) + 10 * (cas a * cas b)

theorem ap_cas2 (r : Nat) : ∀ a, 3 * sr (fun l => dc2 (r + 2 * l)) (a + 1) =
    ((a : Int) + 1) * ((a : Int) + (r : Int) + 1) * rhs a (a + r)
  | 0 => by
    show 3 * (0 + dc2 (r + 2 * 0)) = ((0 : Int) + 1) * ((0 : Int) + (r : Int) + 1) * rhs 0 (0 + r)
    rw [Nat.mul_zero, Nat.add_zero, Nat.zero_add]
    show 3 * (0 + ((r : Int) + 1) * (((r : Int) * ((r : Int) + 2)) * ((r : Int) * ((r : Int) + 2)))) =
      ((0 : Int) + 1) * ((0 : Int) + (r : Int) + 1) *
        (3 * (((0 : Int) * ((0 : Int) + 2)) * ((0 : Int) * ((0 : Int) + 2))) +
          3 * (((r : Int) * ((r : Int) + 2)) * ((r : Int) * ((r : Int) + 2))) +
          10 * (((0 : Int) * ((0 : Int) + 2)) * ((r : Int) * ((r : Int) + 2))))
    generalize (r : Int) = R; lib_int
  | a + 1 => by
    have ih := ap_cas2 r a
    show 3 * (sr (fun l => dc2 (r + 2 * l)) (a + 1) + dc2 (r + 2 * (a + 1))) = _
    rw [show 3 * (sr (fun l => dc2 (r + 2 * l)) (a + 1) + dc2 (r + 2 * (a + 1))) =
      3 * sr (fun l => dc2 (r + 2 * l)) (a + 1) + 3 * dc2 (r + 2 * (a + 1)) by
        generalize sr (fun l => dc2 (r + 2 * l)) (a + 1) = X; generalize dc2 (r + 2 * (a + 1)) = Y; lib_int, ih]
    show ((a : Int) + 1) * ((a : Int) + (r : Int) + 1) *
        (3 * (((a : Int) * ((a : Int) + 2)) * ((a : Int) * ((a : Int) + 2))) +
          3 * ((((a : Int) + (r : Int)) * (((a : Int) + (r : Int)) + 2)) * (((a : Int) + (r : Int)) * (((a : Int) + (r : Int)) + 2))) +
          10 * (((a : Int) * ((a : Int) + 2)) * (((a : Int) + (r : Int)) * (((a : Int) + (r : Int)) + 2)))) +
        3 * ((((r : Int) + 2 * ((a : Int) + 1)) + 1) *
          ((((r : Int) + 2 * ((a : Int) + 1)) * (((r : Int) + 2 * ((a : Int) + 1)) + 2)) *
           (((r : Int) + 2 * ((a : Int) + 1)) * (((r : Int) + 2 * ((a : Int) + 1)) + 2)))) =
      (((a : Int) + 1) + 1) * (((a : Int) + 1) + (r : Int) + 1) *
        (3 * ((((a : Int) + 1) * (((a : Int) + 1) + 2)) * (((a : Int) + 1) * (((a : Int) + 1) + 2))) +
          3 * (((((a : Int) + 1) + (r : Int)) * ((((a : Int) + 1) + (r : Int)) + 2)) *
            ((((a : Int) + 1) + (r : Int)) * ((((a : Int) + 1) + (r : Int)) + 2))) +
          10 * ((((a : Int) + 1) * (((a : Int) + 1) + 2)) * ((((a : Int) + 1) + (r : Int)) * ((((a : Int) + 1) + (r : Int)) + 2))))
    exact step_int (a : Int) (r : Int)

/-- **Second moment of the Casimir under SU(2) fusion.** -/
theorem fusion_cas2 (a r : Nat) :
    3 * LibAFusionCount.S 1 dc2 a r = ((a : Int) + 1) * ((a : Int) + (r : Int) + 1) * rhs a (a + r) := by
  rw [fusion_ap dc2 r a, ap_cas2 r a]

end LibAFusionCas2

#print axioms LibAFusionCas2.step_gen
#print axioms LibAFusionCas2.step_int
#print axioms LibAFusionCas2.ap_cas2
#print axioms LibAFusionCas2.fusion_cas2
