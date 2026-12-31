/-
  ym/TwRun — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 49): the sum over the modes with the errors put in.
  θ = k + y with −1 ≤ 2 y_i ≤ 1, S = |θ|, W S⁵ = 1, E = |e|², nt the balance of ym/TwAng, ν (N + 1)² ≤ 1.
    dist     on the shell j: j + 1 ≤ 2 |θ|
    err      W ν q |θ|² (|θ|² E) ≤ 2 q E ν/(j + 1)
    run      **if G ≥ W (nt(θ) − ν q |θ|² |θ|² E) on every shell and G ≥ −A at k = 0, then
             24 cube G (N + 1) ≥ E (24 D (Σ_{j≤N} 1/(j + 1) − 1) − Cs) − 24 (A + 156 q E)**, D = 2 α − β ≥ 0
  The error is the one of ym/TwPert.pert when κ is a multiple of ν |θ|².  HYPOTHESES: the lengths and weights for k ≠ 0, and the bound −A of the mode
  k = 0.  That the exponent of the slice has the form G is not proved here.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwFirst

namespace TwRun

open YMChain QBinom UVRec GaussLoss GaussSum
open SU2Char (cN)
open TwLog (Hr)
open TwAng (ip sq3 nt)
open TwGroup (pw mul2)
open TwOrbAll (cube)
open TwOnion (On Ed)
open TwGrow (c24)
open TwErr (c26 bd)
open TwFirst (Hy Cs)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem two_le (h1 : O.le K.zero K.one) (n a y : R) (n1 : O.le K.one n) (h : a = n ∨ a = K.neg n) (hy : Hy K O y) :
    O.le (K.mul n n) (K.mul (K.mul (tw K) (tw K)) (K.mul (K.add a y) (K.add a y))) := by
  have n0 := O.le_trans _ _ _ h1 n1
  cases h with
  | inl h =>
    have t : O.le n (K.mul (tw K) (K.add n y)) := of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ hy.1) (to_sub K O _ _ n1)) (by
      unfold tw
      lib_ring)
    rw [h]
    refine O.le_trans _ _ _ (mul2 K O _ _ _ _ n0 n0 t t) (R2aAbs.leq K O _ _ ?_)
    generalize tw K = t
    lib_ring
  | inr h =>
    have t : O.le n (K.mul (tw K) (K.add n (K.neg y))) := of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ hy.2) (to_sub K O _ _ n1)) (by
      unfold tw
      lib_ring)
    rw [h]
    refine O.le_trans _ _ _ (mul2 K O _ _ _ _ n0 n0 t t) (R2aAbs.leq K O _ _ ?_)
    generalize tw K = t
    lib_ring

theorem c1 (h1 : O.le K.zero K.one) (j : Nat) : O.le K.one (cN K (j + 1)) := by
  refine of_cert K O _ _ _ (SU2CharExp.cN_nn K O h1 j) ?_
  show K.add (K.add K.one (cN K j)) (K.neg K.one) = _
  generalize cN K j = n
  lib_ring

/-- **the distance of a shell from the origin** -/
theorem dist (h1 : O.le K.zero K.one) (y1 y2 y3 : R) (h2 : Hy K O y1) (h3 : Hy K O y2) (h4 : Hy K O y3) (j : Nat) (a b c : R) (h : On K j a b c) (S : R) (S0 : O.le K.zero S)
    (SS : K.mul S S = sq3 K (K.add a y1) (K.add b y2) (K.add c y3)) : O.le (cN K (j + 1)) (K.mul (tw K) S) := by
  have t0 : O.le K.zero (tw K) := nn_add K O _ _ h1 h1
  have m0 := O.mul_nonneg _ _ t0 t0
  have n1 := c1 K O h1 j
  refine TwGrow.rt K O h1 _ _ n1 (O.mul_nonneg _ _ t0 S0) ?_
  have x2 := O.mul_nonneg _ _ m0 (TwistGap.sq0 K O (K.add a y1))
  have y2' := O.mul_nonneg _ _ m0 (TwistGap.sq0 K O (K.add b y2))
  have z2 := O.mul_nonneg _ _ m0 (TwistGap.sq0 K O (K.add c y3))
  have e : K.mul (K.mul (tw K) S) (K.mul (tw K) S) = K.mul (K.mul (tw K) (tw K)) (sq3 K (K.add a y1) (K.add b y2) (K.add c y3)) := by
    rw [← SS]
    generalize tw K = t
    lib_ring
  rw [e]
  cases h.2 with
  | inl w =>
    refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ (two_le K O h1 _ a y1 n1 w h2)) (nn_add K O _ _ y2' z2)) ?_
    unfold sq3
    generalize K.mul (tw K) (tw K) = m
    lib_ring
  | inr w =>
    cases w with
    | inl w =>
      refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ (two_le K O h1 _ b y2 n1 w h3)) (nn_add K O _ _ x2 z2)) ?_
      unfold sq3
      generalize K.mul (tw K) (tw K) = m
      lib_ring
    | inr w =>
      refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ (two_le K O h1 _ c y3 n1 w h4)) (nn_add K O _ _ x2 y2')) ?_
      unfold sq3
      generalize K.mul (tw K) (tw K) = m
      lib_ring

/-- **the error of one mode** -/
theorem err (h1 : O.le K.zero K.one) (n u S W ν q E m : R) (S0 : O.le K.zero S) (W0 : O.le K.zero W) (u0 : O.le K.zero u) (ν0 : O.le K.zero ν) (q0 : O.le K.zero q) (E0 : O.le K.zero E)
    (SS : K.mul S S = m) (hW : K.mul W (pw K S 5) = K.one) (hu : K.mul n u = K.one) (hd : O.le n (K.mul (tw K) S)) :
    O.le (K.mul W (K.mul (K.mul (K.mul ν q) m) (K.mul m E))) (K.mul (K.mul (tw K) (K.mul q E)) (K.mul ν u)) := by
  have i0 := O.mul_nonneg _ _ W0 (TwGroup.pw_nn K O h1 S S0 4)
  have hi : K.mul (K.mul W (pw K S 4)) S = K.one := by
    rw [← hW]
    show _ = K.mul W (K.mul (pw K S 4) S)
    generalize pw K S 4 = p
    lib_ring
  have p4 : pw K S 4 = K.mul (K.mul S S) (K.mul S S) := by
    show K.mul (K.mul (K.mul (K.mul K.one S) S) S) S = _
    lib_ring
  have a := O.mul_nonneg _ _ (O.mul_nonneg _ _ ν0 (O.mul_nonneg _ _ q0 E0)) (O.mul_nonneg _ _ (O.mul_nonneg _ _ i0 u0) (to_sub K O _ _ hd))
  refine of_cert K O _ _ _ a ?_
  have f : K.mul (K.mul (K.mul W (pw K S 4)) u) (K.add (K.mul (tw K) S) (K.neg n)) =
      K.add (K.mul (K.mul (K.mul W (pw K S 4)) S) (K.mul (tw K) u)) (K.neg (K.mul (K.mul n u) (K.mul W (pw K S 4)))) := by
    generalize pw K S 4 = p
    generalize tw K = t
    lib_ring
  rw [f, hi, hu, p4, SS]
  generalize tw K = t
  lib_ring

variable (d1 d2 d3 α β : R)

/-- **the sum over the modes with errors** -/
theorem run (r : Nat → R) (hr : ∀ j, K.mul (cN K (j + 1)) (r j) = K.one) (r0 : ∀ j, O.le K.zero (r j)) (h1 : O.le K.zero K.one) (a0 : O.le K.zero α) (b0 : O.le K.zero β)
    (D0 : O.le K.zero (K.add (K.add α α) (K.neg β))) (y1 y2 y3 : R) (h2 : Hy K O y1) (h3 : Hy K O y2) (h4 : Hy K O y3) (S W : R → R → R → R)
    (hT : ∀ a b c, O.le (fo K) (sq3 K a b c) → ∃ T w, (O.le K.zero T ∧ K.mul T T = sq3 K a b c) ∧ O.le K.zero w ∧ K.mul w (pw K T 5) = K.one)
    (hS : ∀ a b c, O.le K.one (sq3 K a b c) → O.le K.zero (S a b c) ∧ K.mul (S a b c) (S a b c) = sq3 K (K.add a y1) (K.add b y2) (K.add c y3))
    (hW : ∀ a b c, O.le K.one (sq3 K a b c) → O.le K.zero (W a b c) ∧ K.mul (W a b c) (pw K (S a b c) 5) = K.one) (W0 : W K.zero K.zero K.zero = K.zero)
    (N : Nat) (ν q A : R) (ν0 : O.le K.zero ν) (q0 : O.le K.zero q) (hν : O.le (K.mul ν (K.mul (cN K (N + 1)) (cN K (N + 1)))) K.one) (G : R → R → R → R)
    (g0 : O.le (K.neg A) (G K.zero K.zero K.zero))
    (hG : ∀ j, j < N + 1 → ∀ a b c, On K j a b c → O.le (K.mul (W a b c) (K.add (nt K d1 d2 d3 α β (K.add a y1) (K.add b y2) (K.add c y3))
      (K.neg (K.mul (K.mul (K.mul ν q) (sq3 K (K.add a y1) (K.add b y2) (K.add c y3))) (K.mul (sq3 K (K.add a y1) (K.add b y2) (K.add c y3)) (sq3 K d1 d2 d3)))))) (G a b c)) :
    O.le (K.add (K.mul (sq3 K d1 d2 d3) (K.add (K.mul (c24 K) (K.mul (K.add (K.add α α) (K.neg β)) (K.add (Hr K r (N + 1)) (K.neg K.one)))) (K.neg (Cs K α β))))
        (K.neg (K.mul (c24 K) (K.add A (K.mul (K.mul (c26 K) (K.mul (tw K) (K.mul q (sq3 K d1 d2 d3)))) (K.add K.one (tw K)))))))
      (K.mul (c24 K) (cube K G (N + 1))) := by
  have t0 : O.le K.zero (tw K) := nn_add K O _ _ h1 h1
  have E0 : O.le K.zero (sq3 K d1 d2 d3) := nn_add K O _ _ (TwistGap.sq0 K O d1) (nn_add K O _ _ (TwistGap.sq0 K O d2) (TwistGap.sq0 K O d3))
  have C0 := O.mul_nonneg _ _ t0 (O.mul_nonneg _ _ q0 E0)
  have g := TwFirst.grow1 K O d1 d2 d3 α β r hr r0 h1 a0 b0 D0 y1 y2 y3 h2 h3 h4 S W hT hS hW W0 N
  have b := TwErr.both K O r hr r0 h1
    (fun a b c => K.add (K.mul (W a b c) (nt K d1 d2 d3 α β (K.add a y1) (K.add b y2) (K.add c y3))) (K.neg (G a b c))) A (K.mul (tw K) (K.mul q (sq3 K d1 d2 d3))) ν C0 ν0 N hν (by
      show O.le (K.add (K.mul (W K.zero K.zero K.zero) _) (K.neg (G K.zero K.zero K.zero))) A
      rw [W0]
      refine of_cert K O _ _ _ (to_sub K O _ _ g0) ?_
      generalize G K.zero K.zero K.zero = x
      generalize nt K d1 d2 d3 α β (K.add K.zero y1) (K.add K.zero y2) (K.add K.zero y3) = z
      lib_ring) (fun j hj a b c h => by
      have big : O.le K.one (sq3 K a b c) := by
        have n1 := c1 K O h1 j
        have n2 := O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring : (K.one : R) = K.mul K.one K.one)) (mul2 K O _ _ _ _ h1 h1 n1 n1)
        have sq : ∀ x, Ed K j x → K.mul x x = K.mul (cN K (j + 1)) (cN K (j + 1)) := fun x w => by
          cases w with
          | inl w => rw [w]
          | inr w =>
            rw [w]
            generalize cN K (j + 1) = n
            lib_ring
        have a2 := TwistGap.sq0 K O a
        have b2 := TwistGap.sq0 K O b
        have c2 := TwistGap.sq0 K O c
        refine O.le_trans _ _ _ n2 ?_
        cases h.2 with
        | inl w =>
          rw [← sq a w]
          refine of_cert K O _ _ _ (nn_add K O _ _ b2 c2) ?_
          unfold sq3
          lib_ring
        | inr w =>
          cases w with
          | inl w =>
            rw [← sq b w]
            refine of_cert K O _ _ _ (nn_add K O _ _ a2 c2) ?_
            unfold sq3
            lib_ring
          | inr w =>
            rw [← sq c w]
            refine of_cert K O _ _ _ (nn_add K O _ _ a2 b2) ?_
            unfold sq3
            lib_ring
      have s := hS a b c big
      have w := hW a b c big
      have d := dist K O h1 y1 y2 y3 h2 h3 h4 j a b c h (S a b c) s.1 s.2
      have e := err K O h1 (cN K (j + 1)) (r j) (S a b c) (W a b c) ν q (sq3 K d1 d2 d3) _ s.1 w.1 (r0 j) ν0 q0 E0 s.2 w.2 (hr j) d
      have p := O.mul_nonneg _ _ C0 (O.mul_nonneg _ _ (O.mul_nonneg _ _ (r0 j) (r0 j)) (O.mul_nonneg _ _ (r0 j) (r0 j)))
      refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (to_sub K O _ _ (hG j hj a b c h)) (to_sub K O _ _ e)) p) ?_
      unfold bd
      generalize nt K d1 d2 d3 α β (K.add a y1) (K.add b y2) (K.add c y3) = v
      generalize sq3 K (K.add a y1) (K.add b y2) (K.add c y3) = m
      generalize sq3 K d1 d2 d3 = E
      generalize G a b c = x
      generalize W a b c = z
      generalize r j = u
      generalize tw K = t
      lib_ring)
  have e := TwOrbAll.cube_ad K (fun a b c => K.add (K.mul (W a b c) (nt K d1 d2 d3 α β (K.add a y1) (K.add b y2) (K.add c y3))) (K.neg (G a b c))) G (N + 1)
  rw [TwOrbAll.cube_cg K (fun a b c => K.add (K.add (K.mul (W a b c) (nt K d1 d2 d3 α β (K.add a y1) (K.add b y2) (K.add c y3))) (K.neg (G a b c))) (G a b c))
    (fun a b c => K.mul (W a b c) (nt K d1 d2 d3 α β (K.add a y1) (K.add b y2) (K.add c y3))) (N + 1) (fun a b c => by
      generalize K.mul (W a b c) (nt K d1 d2 d3 α β (K.add a y1) (K.add b y2) (K.add c y3)) = x
      generalize G a b c = y
      lib_ring)] at e
  rw [e] at g
  refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ g) (O.mul_nonneg _ _ (TwGrow.c240 K O h1) (to_sub K O _ _ b))) ?_
  generalize cube K (fun a b c => K.add (K.mul (W a b c) (nt K d1 d2 d3 α β (K.add a y1) (K.add b y2) (K.add c y3))) (K.neg (G a b c))) (N + 1) = z1
  generalize cube K G (N + 1) = z2
  generalize K.add A (K.mul (K.mul (c26 K) (K.mul (tw K) (K.mul q (sq3 K d1 d2 d3)))) (K.add K.one (tw K))) = z3
  generalize K.mul (sq3 K d1 d2 d3) (K.add (K.mul (c24 K) (K.mul (K.add (K.add α α) (K.neg β)) (K.add (Hr K r (N + 1)) (K.neg K.one)))) (K.neg (Cs K α β))) = z4
  generalize c24 K = c
  lib_ring

end TwRun
#print axioms TwRun.two_le
#print axioms TwRun.c1
#print axioms TwRun.dist
#print axioms TwRun.err
#print axioms TwRun.run
