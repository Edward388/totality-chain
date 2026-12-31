/-
  ym/TwSign — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 66): the exponents of all modes at one step of the
  background.
  w(k) is the exponent of the mode k, for both polarisations and for twice the logarithm (ym/TwDuo), D = |d|² with ε² d the change of the background,
  r_j = 1/(j + 1).  Suppose w(k) ≤ −ε (W nt(d, k + y) − b3) on every shell, b3 with the constant D C (ym/TwUnit.mode), and w(0) ≤ ε D A at the mode zero.
    cube_ml  a factor leaves the sum over a cube
    sgn      **24 Σ_k w(k) ≤ −ε D (24 (2 α − β)(Σ_{j≤N} 1/(j+1) − 1) − Cs − 24 (A + 104 C))**
  So the determinants of all modes together are smaller for a moving background, by the harmonic sum up to the number of shells, whatever the phases y are,
  up to a constant which does not depend on the side: the Gaussian weight of a moving background grows, which lowers the coefficient of |d|² in the action.  In ym/TwFull α = 3 and β is near 8/3.  This is the sign of the running of the coupling for the
  open chain in time under the HYPOTHESES listed, among them the bound at the mode zero, which is not proved here; the higher orders are not treated.
  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwUnit

namespace TwSign

open YMChain QBinom UVRec GaussLoss GaussSum
open SU2Char (cN)
open TwLog (Hr)
open TwAng (sq3 nt)
open TwGroup (pw)
open TwOrbAll (cube sy)
open TwOnion (On)
open TwGrow (c24)
open TwFirst (Hy Cs)
open TwThird (b3 tb)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sy_ml (c : R) (f : R → R) (N : Nat) : sy K (fun a => K.mul c (f a)) N = K.mul c (sy K f N) := by
  show K.add (K.mul c (f K.zero)) (Hr K (fun i => K.add (K.mul c (f (cN K (i + 1)))) (K.mul c (f (K.neg (cN K (i + 1)))))) N) = _
  rw [TwNet.Hr_cg K _ (fun i => K.mul c (K.add (f (cN K (i + 1))) (f (K.neg (cN K (i + 1)))))) (fun i => by
    generalize f (cN K (i + 1)) = a
    generalize f (K.neg (cN K (i + 1))) = b
    lib_ring) N, TwNet.Hr_ml]
  show _ = K.mul c (K.add (f K.zero) (Hr K (fun i => K.add (f (cN K (i + 1))) (f (K.neg (cN K (i + 1))))) N))
  generalize Hr K (fun i => K.add (f (cN K (i + 1))) (f (K.neg (cN K (i + 1))))) N = a
  generalize f K.zero = b
  lib_ring

/-- **a factor leaves the sum** -/
theorem cube_ml (c : R) (F : R → R → R → R) (N : Nat) : cube K (fun x y z => K.mul c (F x y z)) N = K.mul c (cube K F N) := by
  show sy K (fun a => sy K (fun b => sy K (fun e => K.mul c (F a b e)) N) N) N = _
  rw [TwOrbAll.sy_cg K _ (fun a => K.mul c (sy K (fun b => sy K (fun e => F a b e) N) N)) (fun a => by
    rw [TwOrbAll.sy_cg K _ (fun b => K.mul c (sy K (fun e => F a b e) N)) (fun b => sy_ml K c (fun e => F a b e) N) N]
    exact sy_ml K c (fun b => sy K (fun e => F a b e) N) N) N]
  exact sy_ml K c (fun a => sy K (fun b => sy K (fun e => F a b e) N) N) N

/-- **the exponents of all modes** -/
theorem sgn (r : Nat → R) (hr : ∀ j, K.mul (cN K (j + 1)) (r j) = K.one) (r0 : ∀ j, O.le K.zero (r j)) (d1 d2 d3 α β : R)
    (h1 : O.le K.zero K.one) (a0 : O.le K.zero α) (b0 : O.le K.zero β)
    (D0 : O.le K.zero (K.add (K.add α α) (K.neg β))) (y1 y2 y3 : R) (h2 : Hy K O y1) (h3 : Hy K O y2) (h4 : Hy K O y3) (S W : R → R → R → R)
    (hT : ∀ a b c, O.le (fo K) (sq3 K a b c) → ∃ T w, (O.le K.zero T ∧ K.mul T T = sq3 K a b c) ∧ O.le K.zero w ∧ K.mul w (pw K T 5) = K.one)
    (hS : ∀ a b c, O.le K.one (sq3 K a b c) → O.le K.zero (S a b c) ∧ K.mul (S a b c) (S a b c) = sq3 K (K.add a y1) (K.add b y2) (K.add c y3))
    (hW : ∀ a b c, O.le K.one (sq3 K a b c) → O.le K.zero (W a b c) ∧ K.mul (W a b c) (pw K (S a b c) 5) = K.one) (W0 : W K.zero K.zero K.zero = K.zero)
    (N : Nat) (ν ω C A Λ ε : R) (C0 : O.le K.zero C) (ν0 : O.le K.zero ν) (ω0 : O.le K.zero ω) (hν : O.le (K.mul ν (K.mul (cN K (N + 1)) (cN K (N + 1)))) K.one)
    (hω : O.le (K.mul ω (cN K (N + 1))) K.one) (hl : K.mul Λ ε = K.one) (Λ0 : O.le K.zero Λ) (e0 : O.le K.zero ε) (w : R → R → R → R)
    (w0 : O.le (w K.zero K.zero K.zero) (K.mul ε (K.mul (sq3 K d1 d2 d3) A)))
    (hw : ∀ j, j < N + 1 → ∀ a b c, On K j a b c → O.le (w a b c) (K.neg (K.mul ε (K.add (K.mul (W a b c) (nt K d1 d2 d3 α β (K.add a y1) (K.add b y2) (K.add c y3)))
      (K.neg (b3 K r (K.mul (sq3 K d1 d2 d3) C) ν ω j)))))) :
    O.le (K.mul (c24 K) (cube K w (N + 1)))
      (K.neg (K.mul (K.mul ε (sq3 K d1 d2 d3)) (K.add (K.add (K.mul (c24 K) (K.mul (K.add (K.add α α) (K.neg β)) (K.add (Hr K r (N + 1)) (K.neg K.one)))) (K.neg (Cs K α β)))
        (K.neg (K.mul (c24 K) (tb K A C)))))) := by
  have E0 : O.le K.zero (sq3 K d1 d2 d3) := nn_add K O _ _ (TwistGap.sq0 K O d1) (nn_add K O _ _ (TwistGap.sq0 K O d2) (TwistGap.sq0 K O d3))
  have q := TwThird.run3 K O r hr r0 d1 d2 d3 α β h1 a0 b0 D0 y1 y2 y3 h2 h3 h4 S W hT hS hW W0 N ν ω (K.mul (sq3 K d1 d2 d3) C) (K.mul (sq3 K d1 d2 d3) A)
    (O.mul_nonneg _ _ E0 C0) ν0 ω0 hν hω (fun a b c => K.mul (K.neg Λ) (w a b c)) (by
      refine of_cert K O _ _ _ (O.mul_nonneg _ _ Λ0 (to_sub K O _ _ w0)) ?_
      generalize sq3 K d1 d2 d3 = D
      generalize w K.zero K.zero K.zero = z
      have f : K.mul Λ (K.add (K.mul ε (K.mul D A)) (K.neg z)) = K.add (K.mul (K.mul Λ ε) (K.mul D A)) (K.neg (K.mul Λ z)) := by lib_ring
      rw [f, hl]
      lib_ring) (fun j hj a b c ho => by
      refine of_cert K O _ _ _ (O.mul_nonneg _ _ Λ0 (to_sub K O _ _ (hw j hj a b c ho))) ?_
      generalize b3 K r (K.mul (sq3 K d1 d2 d3) C) ν ω j = bb
      generalize K.mul (W a b c) (nt K d1 d2 d3 α β (K.add a y1) (K.add b y2) (K.add c y3)) = m
      generalize w a b c = z
      have f : K.mul Λ (K.add (K.neg (K.mul ε (K.add m (K.neg bb)))) (K.neg z)) = K.add (K.neg (K.mul (K.mul Λ ε) (K.add m (K.neg bb)))) (K.neg (K.mul Λ z)) := by lib_ring
      rw [f, hl]
      lib_ring)
  rw [cube_ml] at q
  have t : tb K (K.mul (sq3 K d1 d2 d3) A) (K.mul (sq3 K d1 d2 d3) C) = K.mul (sq3 K d1 d2 d3) (tb K A C) := by
    unfold tb
    generalize sq3 K d1 d2 d3 = D
    generalize TwErr.c26 K = c
    generalize fo K = f
    lib_ring
  rw [t] at q
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ e0 (to_sub K O _ _ q)) ?_
  generalize cube K w (N + 1) = s
  generalize sq3 K d1 d2 d3 = D
  generalize K.add (K.mul (c24 K) (K.mul (K.add (K.add α α) (K.neg β)) (K.add (Hr K r (N + 1)) (K.neg K.one)))) (K.neg (Cs K α β)) = m
  generalize tb K A C = b
  generalize c24 K = c
  have f : K.mul ε (K.add (K.mul c (K.mul (K.neg Λ) s)) (K.neg (K.add (K.mul D m) (K.neg (K.mul c (K.mul D b)))))) =
      K.add (K.neg (K.mul (K.mul Λ ε) (K.mul c s))) (K.neg (K.mul ε (K.add (K.mul D m) (K.neg (K.mul c (K.mul D b)))))) := by lib_ring
  rw [f, hl]
  lib_ring

end TwSign
#print axioms TwSign.sy_ml
#print axioms TwSign.cube_ml
#print axioms TwSign.sgn
