/-
  ym/TwShel — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 64): the errors of one mode are of the kinds of
  ym/TwThird.
  A = c r with 0 ≤ r ≤ 1, 0 ≤ ε ≤ 1, 0 ≤ D ≤ 1, a_1 = l c²; X = ε² A² D and Y = ε A³ D as in ym/TwErrs.
    k1, k2   the constants, polynomials in c, l and the numbers of ym/TwErrs, which do not depend on ε, r and D
    fin      **2 Br + Bq + Bz ≤ ε D (k1 ε r² + k2 r⁴)**
    b3s      ε r² k1 + r⁴ k2 ≤ b3 with C = k1 + k2, ν = 0, ω = ε, when r is the r_j of the shell
  In the units of ym/TwThird the main term of a mode has the same factor ε, and the sum of the errors over the modes is bounded by a constant while the
  main term grows with the number of shells.  The errors carry the factor D, as the main term does through |e|².
  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwErrs
import ym.RingZ

namespace TwShel

open YMChain QBinom UVRec GaussLoss
open TwErrs (Br Bz Bq ml)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- between 0 and 1 -/
def I1 (a : R) : Prop := O.le K.zero a ∧ O.le a K.one

theorem i2 (a b : R) (ha : I1 K O a) (hb : I1 K O b) : I1 K O (K.mul a b) :=
  ⟨O.mul_nonneg _ _ ha.1 hb.1, O.le_trans _ _ _ (TwGroup.mul2 K O _ _ _ _ ha.1 hb.1 ha.2 hb.2) (R2aAbs.leq K O _ _ (K.one_mul _))⟩

/-- the fourth power -/
def p4 (r : R) : R := K.mul (K.mul r r) (K.mul r r)

/-- the constant of the errors of the second kind -/
def k1 (F k κ1 θ η hf l c : R) : R := K.mul (K.mul c c) (K.add (K.mul (tw K) (K.mul (K.add (K.mul F k) κ1) (K.mul θ (K.add K.one η))))
  (K.add (K.mul (K.add K.one (tw K)) (K.add K.one (K.mul l (K.mul c c)))) (K.mul hf (K.mul (K.mul (K.add K.one (tw K)) (tw K)) (K.mul (K.mul l (K.mul c c)) (tw K))))))
/-- the constant of the errors of the third kind -/
def k2 (F k κ1 θ σ hf c q : R) : R := K.mul (p4 K c) (K.add (K.mul (tw K) (K.mul (K.mul θ σ) (K.add (K.mul F c) (K.add (K.mul F k) κ1))))
  (K.add (K.add (K.mul (K.mul (K.mul (K.add K.one (tw K)) (K.add K.one (tw K))) (K.mul (tw K) (tw K))) (K.mul c c))
    (K.mul (K.mul (K.mul (K.add K.one (tw K)) (K.mul (tw K) (tw K))) q) (K.mul c (K.mul c c)))) (K.mul hf c)))

/-- **the kinds of the errors** -/
theorem fin (h1 : O.le K.zero K.one) (F k κ1 θ η σ hf l c q ε r D : R) (F0 : O.le K.zero F) (k0 : O.le K.zero k) (κ0 : O.le K.zero κ1) (t0 : O.le K.zero θ) (s0 : O.le K.zero σ)
    (hf0 : O.le K.zero hf) (l0 : O.le K.zero l) (c0 : O.le K.zero c) (q0 : O.le K.zero q) (hε : I1 K O ε) (hr : I1 K O r) (hD : I1 K O D) :
    O.le (K.add (K.add (K.mul (tw K) (Br K F k κ1 θ η σ (K.mul (K.mul ε ε) (K.mul (K.mul (K.mul c r) (K.mul c r)) D)) (K.mul ε (K.mul (K.mul (K.mul c r) (K.mul (K.mul c r) (K.mul c r))) D))))
          (Bq K ε (K.mul c r) D q))
        (Bz K hf (K.mul l (K.mul (K.mul c r) (K.mul c r))) (K.mul (K.mul ε ε) (K.mul (K.mul (K.mul c r) (K.mul c r)) D)) (K.mul ε (K.mul (K.mul (K.mul c r) (K.mul (K.mul c r) (K.mul c r))) D))))
      (K.mul (K.mul ε D) (K.add (K.mul (k1 K F k κ1 θ η hf l c) (K.mul ε (K.mul r r))) (K.mul (k2 K F k κ1 θ σ hf c q) (p4 K r)))) := by
  have w0 : O.le K.zero (tw K) := nn_add K O _ _ h1 h1
  have w3 := nn_add K O _ _ h1 w0
  have rr := i2 K O r r hr hr
  have ee := i2 K O ε ε hε hε
  have c2 := O.mul_nonneg _ _ c0 c0
  have c4 : O.le K.zero (p4 K c) := O.mul_nonneg _ _ c2 c2
  have r4 : O.le K.zero (p4 K r) := O.mul_nonneg _ _ rr.1 rr.1
  have Z := O.mul_nonneg _ _ (O.mul_nonneg _ _ hε.1 hD.1) (O.mul_nonneg _ _ c4 r4)
  have V := O.mul_nonneg _ _ (O.mul_nonneg _ _ hε.1 hD.1) (O.mul_nonneg _ _ c2 (O.mul_nonneg _ _ hε.1 rr.1))
  have B0 := nn_add K O _ _ (O.mul_nonneg _ _ F0 k0) κ0
  have ts := O.mul_nonneg _ _ w0 (O.mul_nonneg _ _ t0 s0)
  have y1 := to_sub K O _ _ (i2 K O _ _ ee (i2 K O r D hr hD)).2
  have y2 := to_sub K O _ _ (i2 K O _ _ ee (i2 K O ε D hε hD)).2
  have y3 := to_sub K O _ _ (i2 K O _ _ hε (i2 K O _ D rr hD)).2
  have y4 := to_sub K O _ _ (i2 K O _ _ hr (i2 K O _ D rr hD)).2
  have y5 := to_sub K O _ _ rr.2
  have k4 := O.mul_nonneg _ _ w0 w0
  have a1 := O.mul_nonneg _ _ Z (O.mul_nonneg _ _ (O.mul_nonneg _ _ ts (O.mul_nonneg _ _ F0 c0)) y1)
  have a2 := O.mul_nonneg _ _ Z (O.mul_nonneg _ _ (O.mul_nonneg _ _ ts B0) y2)
  have a3 := O.mul_nonneg _ _ Z (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ w3 w3) k4) c2) y3)
  have a4 := O.mul_nonneg _ _ Z (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ w3 k4) q0) (O.mul_nonneg _ _ c0 c2)) y4)
  have a5 := O.mul_nonneg _ _ Z (O.mul_nonneg _ _ (O.mul_nonneg _ _ hf0 c0) y1)
  have lc := O.mul_nonneg _ _ l0 c2
  have a6 := O.mul_nonneg _ _ V (O.mul_nonneg _ _ (O.mul_nonneg _ _ w3 lc) y5)
  have a7 := O.mul_nonneg _ _ V (O.mul_nonneg _ _ (O.mul_nonneg _ _ hf0 (O.mul_nonneg _ _ (O.mul_nonneg _ _ w3 w0) (O.mul_nonneg _ _ lc w0))) y5)
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ a1 a2) (nn_add K O _ _ a3 a4)) (nn_add K O _ _ a5 (nn_add K O _ _ a6 a7))) ?_
  unfold k1 k2 Br Bz Bq p4 tw
  ring_z

/-- **the bound of a shell** -/
theorem b3s (C1 C2 ε : R) (r : Nat → R) (j : Nat) (h1 : O.le K.zero C1) (h2 : O.le K.zero C2) (e0 : O.le K.zero ε) (r0 : O.le K.zero (r j)) :
    O.le (K.add (K.mul C1 (K.mul ε (K.mul (r j) (r j)))) (K.mul C2 (p4 K (r j)))) (TwThird.b3 K r (K.add C1 C2) K.zero ε j) := by
  have s := O.mul_nonneg _ _ r0 r0
  refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ h2 (O.mul_nonneg _ _ e0 s)) (O.mul_nonneg _ _ h1 (O.mul_nonneg _ _ s s))) ?_
  unfold TwThird.b3 p4
  lib_ring

end TwShel
#print axioms TwShel.i2
#print axioms TwShel.fin
#print axioms TwShel.b3s
