/-
  ym/TwFirst — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 48): the first shell of the sum over the modes, with
  a constant which does not depend on the phases.
  The phases are reduced to −1 ≤ 2 y_i ≤ 1.  Then |k + y| ≥ 1/2 for every k ≠ 0 with a coordinate ±1.
    half     1 ≤ 4 (a + y)² for a = ±1
    pt       **S = |x| ≥ 1/2 and W S⁵ = 1 give W nt(x) ≥ −8 β E**
    lb       a lower bound m on a set of points closed under the signs and the cyclic shifts gives 24 m for the sum over an orbit
    grow1    **24 cube (W nt) (N + 1) ≥ E (24 D (Σ_{j≤N} 1/(j + 1) − 1) − Cs)**, D = 2 α − β ≥ 0, with Cs a number made of α and β only,
             when the weight W is put to zero at k = 0
  This is ym/TwGrow.grow without its hypothesis on the first shell.  The mode k = 0 is left out: its length |y| has no lower bound, and it has to be treated
  by itself.  The lengths and the weights for k ≠ 0 are hypotheses.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwErr

namespace TwFirst

open YMChain QBinom UVRec GaussLoss GaussSum
open SU2Char (cN)
open TwLog (Hr)
open TwAng (ip sq3 nt sg Orb)
open TwGroup (pw mul2)
open TwOrb (Orb2)
open TwOrbAll (cube)
open TwOnion (On)
open TwGrow (c24 er)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- a = ±1 -/
def E1 (a : R) : Prop := a = K.one ∨ a = K.neg K.one
/-- a coordinate ±1 -/
def P1 (a b c : R) : Prop := E1 K a ∨ E1 K b ∨ E1 K c
/-- a reduced phase -/
def Hy (y : R) : Prop := O.le (K.neg K.one) (K.mul (tw K) y) ∧ O.le (K.mul (tw K) y) K.one
/-- 8 -/
def c8 : R := K.mul (tw K) (K.mul (tw K) (tw K))

theorem E1n (a : R) (h : E1 K a) : E1 K (K.neg a) := by
  cases h with
  | inl h =>
    rw [h]
    exact Or.inr rfl
  | inr h =>
    rw [h]
    refine Or.inl ?_
    lib_ring

theorem c80 (h1 : O.le K.zero K.one) : O.le K.zero (c8 K) :=
  O.mul_nonneg _ _ (nn_add K O _ _ h1 h1) (O.mul_nonneg _ _ (nn_add K O _ _ h1 h1) (nn_add K O _ _ h1 h1))

/-- **a coordinate which is not zero** -/
theorem half (h1 : O.le K.zero K.one) (a y : R) (h : E1 K a) (hy : Hy K O y) : O.le K.one (K.mul (K.mul (tw K) (tw K)) (K.mul (K.add a y) (K.add a y))) := by
  cases h with
  | inl h =>
    have t : O.le K.one (K.mul (tw K) (K.add K.one y)) := of_cert K O _ _ _ (to_sub K O _ _ hy.1) (by
      unfold tw
      lib_ring)
    rw [h]
    refine O.le_trans _ _ _ (O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (mul2 K O _ _ _ _ h1 h1 t t)) (R2aAbs.leq K O _ _ ?_)
    · lib_ring
    · generalize tw K = t
      lib_ring
  | inr h =>
    have t : O.le K.one (K.mul (tw K) (K.add K.one (K.neg y))) := of_cert K O _ _ _ (to_sub K O _ _ hy.2) (by
      unfold tw
      lib_ring)
    rw [h]
    refine O.le_trans _ _ _ (O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (mul2 K O _ _ _ _ h1 h1 t t)) (R2aAbs.leq K O _ _ ?_)
    · lib_ring
    · generalize tw K = t
      lib_ring

theorem sq_ge (x y z m : R) (m0 : O.le K.zero m) (h : O.le K.one (K.mul m (K.mul x x)) ∨ O.le K.one (K.mul m (K.mul y y)) ∨ O.le K.one (K.mul m (K.mul z z))) :
    O.le K.one (K.mul m (sq3 K x y z)) := by
  have x2 := O.mul_nonneg _ _ m0 (TwistGap.sq0 K O x)
  have y2 := O.mul_nonneg _ _ m0 (TwistGap.sq0 K O y)
  have z2 := O.mul_nonneg _ _ m0 (TwistGap.sq0 K O z)
  cases h with
  | inl h =>
    refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ h) (nn_add K O _ _ y2 z2)) ?_
    unfold sq3
    lib_ring
  | inr h =>
    cases h with
    | inl h =>
      refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ h) (nn_add K O _ _ x2 z2)) ?_
      unfold sq3
      lib_ring
    | inr h =>
      refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ h) (nn_add K O _ _ x2 y2)) ?_
      unfold sq3
      lib_ring

theorem far (h1 : O.le K.zero K.one) (a b c y1 y2 y3 : R) (h : P1 K a b c) (h2 : Hy K O y1) (h3 : Hy K O y2) (h4 : Hy K O y3) :
    O.le K.one (K.mul (K.mul (tw K) (tw K)) (sq3 K (K.add a y1) (K.add b y2) (K.add c y3))) := by
  have t0 : O.le K.zero (tw K) := nn_add K O _ _ h1 h1
  refine sq_ge K O _ _ _ _ (O.mul_nonneg _ _ t0 t0) ?_
  cases h with
  | inl h => exact Or.inl (half K O h1 a y1 h h2)
  | inr h =>
    cases h with
    | inl h => exact Or.inr (Or.inl (half K O h1 b y2 h h3))
    | inr h => exact Or.inr (Or.inr (half K O h1 c y3 h h4))

theorem one_le (a b c : R) (h : P1 K a b c) : O.le K.one (sq3 K a b c) := by
  have s : ∀ a, E1 K a → K.mul a a = K.one := fun a h => by
    cases h with
    | inl h =>
      rw [h]
      lib_ring
    | inr h =>
      rw [h]
      lib_ring
  have a2 := TwistGap.sq0 K O a
  have b2 := TwistGap.sq0 K O b
  have c2 := TwistGap.sq0 K O c
  cases h with
  | inl h =>
    refine of_cert K O _ _ _ (nn_add K O _ _ b2 c2) ?_
    unfold sq3
    rw [s a h]
    lib_ring
  | inr h =>
    cases h with
    | inl h =>
      refine of_cert K O _ _ _ (nn_add K O _ _ a2 c2) ?_
      unfold sq3
      rw [s b h]
      lib_ring
    | inr h =>
      refine of_cert K O _ _ _ (nn_add K O _ _ a2 b2) ?_
      unfold sq3
      rw [s c h]
      lib_ring

variable (d1 d2 d3 α β : R)

/-- **one mode at a distance from the origin** -/
theorem pt (h1 : O.le K.zero K.one) (a0 : O.le K.zero α) (b0 : O.le K.zero β) (x y z S W : R) (S0 : O.le K.zero S) (SS : K.mul S S = sq3 K x y z)
    (big : O.le K.one (K.mul (K.mul (tw K) (tw K)) (sq3 K x y z))) (W0 : O.le K.zero W) (hW : K.mul W (pw K S 5) = K.one) :
    O.le (K.neg (K.mul (c8 K) (K.mul β (sq3 K d1 d2 d3)))) (K.mul W (nt K d1 d2 d3 α β x y z)) := by
  have t0 : O.le K.zero (tw K) := nn_add K O _ _ h1 h1
  have E0 : O.le K.zero (sq3 K d1 d2 d3) := nn_add K O _ _ (TwistGap.sq0 K O d1) (nn_add K O _ _ (TwistGap.sq0 K O d2) (TwistGap.sq0 K O d3))
  have ht : O.le K.one (K.mul (tw K) S) := TwGrow.rt K O h1 _ _ (O.le_refl _) (O.mul_nonneg _ _ t0 S0) (by
    refine O.le_trans _ _ _ (O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) big) (R2aAbs.leq K O _ _ ?_)
    · lib_ring
    · rw [← SS]
      generalize tw K = t
      lib_ring)
  have t2 := mul2 K O _ _ _ _ h1 h1 ht ht
  have t3 := mul2 K O _ _ _ _ h1 (O.mul_nonneg _ _ h1 h1) ht t2
  have q := O.mul_nonneg _ _ (O.mul_nonneg _ _ b0 E0) (O.mul_nonneg _ _ (O.mul_nonneg _ _ W0 (O.mul_nonneg _ _ S0 S0)) (to_sub K O _ _ t3))
  have c := O.mul_nonneg _ _ (O.mul_nonneg _ _ W0 (nn_add K O _ _ a0 b0)) (TwOrb.cs K O d1 d2 d3 x y z)
  refine of_cert K O _ _ _ (nn_add K O _ _ c q) ?_
  have p5 : K.mul W (K.mul (K.mul (K.mul (K.mul (K.mul K.one S) S) S) S) S) = K.one := hW
  have key : K.mul (c8 K) (K.mul β (sq3 K d1 d2 d3)) = K.mul (K.mul (c8 K) (K.mul β (sq3 K d1 d2 d3))) (K.mul W (K.mul (K.mul (K.mul (K.mul (K.mul K.one S) S) S) S) S)) := by
    rw [p5]
    generalize K.mul (c8 K) (K.mul β (sq3 K d1 d2 d3)) = v
    lib_ring
  rw [key]
  unfold nt c8
  rw [← SS]
  generalize sq3 K d1 d2 d3 = E
  generalize ip K d1 d2 d3 x y z = p
  generalize tw K = t
  lib_ring

/-- **from the points to an orbit** -/
theorem lb (F : R → R → R → R) (m : R) (Q : R → R → R → Prop) (qn : ∀ a b c, Q a b c → Q a (K.neg b) c) (qc : ∀ a b c, Q a b c → Q b c a)
    (h : ∀ a b c, Q a b c → O.le m (F a b c)) (x y z : R) (p : Q x y z) : O.le (K.mul (c24 K) m) (Orb2 K F x y z) := by
  have q3 : ∀ a b c, Q a b c → Q a b (K.neg c) := fun a b c w => qc _ _ _ (qc _ _ _ (qn _ _ _ (qc _ _ _ w)))
  have q1 : ∀ a b c, Q a b c → Q (K.neg a) b c := fun a b c w => qc _ _ _ (qn _ _ _ (qc _ _ _ (qc _ _ _ w)))
  have g : ∀ a b c, Q a b c → O.le (K.add m m) (K.add (F a b c) (F (K.neg a) (K.neg b) (K.neg c))) := fun a b c w =>
    O.add_le_add _ _ _ _ (h _ _ _ w) (h _ _ _ (q1 _ _ _ (qn _ _ _ (q3 _ _ _ w))))
  have s : ∀ a b c, Q a b c → O.le (K.add (K.add (K.add m m) (K.add m m)) (K.add (K.add m m) (K.add m m)))
      (sg K (fun x y z => K.add (F x y z) (F (K.neg x) (K.neg y) (K.neg z))) a b c) := fun a b c w =>
    O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ (g _ _ _ w) (g _ _ _ (qn _ _ _ w))) (O.add_le_add _ _ _ _ (g _ _ _ (q3 _ _ _ w)) (g _ _ _ (qn _ _ _ (q3 _ _ _ w))))
  have r := O.add_le_add _ _ _ _ (s x y z p) (O.add_le_add _ _ _ _ (s y z x (qc _ _ _ p)) (s z x y (qc _ _ _ (qc _ _ _ p))))
  refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) r
  unfold c24 fo tw
  lib_ring

/-- the constant of the first shell and of the errors -/
def Cs : R := K.add (K.mul (K.add (c24 K) (tw K)) (er K α β)) (K.mul (K.add K.one (K.add (c24 K) (tw K))) (K.mul (c24 K) (K.mul (c8 K) β)))

/-- **the sum over the modes without a hypothesis on the first shell** -/
theorem grow1 (r : Nat → R) (hr : ∀ j, K.mul (cN K (j + 1)) (r j) = K.one) (r0 : ∀ j, O.le K.zero (r j)) (h1 : O.le K.zero K.one) (a0 : O.le K.zero α) (b0 : O.le K.zero β)
    (D0 : O.le K.zero (K.add (K.add α α) (K.neg β))) (y1 y2 y3 : R) (h2 : Hy K O y1) (h3 : Hy K O y2) (h4 : Hy K O y3) (S W : R → R → R → R)
    (hT : ∀ a b c, O.le (fo K) (sq3 K a b c) → ∃ T w, (O.le K.zero T ∧ K.mul T T = sq3 K a b c) ∧ O.le K.zero w ∧ K.mul w (pw K T 5) = K.one)
    (hS : ∀ a b c, O.le K.one (sq3 K a b c) → O.le K.zero (S a b c) ∧ K.mul (S a b c) (S a b c) = sq3 K (K.add a y1) (K.add b y2) (K.add c y3))
    (hW : ∀ a b c, O.le K.one (sq3 K a b c) → O.le K.zero (W a b c) ∧ K.mul (W a b c) (pw K (S a b c) 5) = K.one) (W0 : W K.zero K.zero K.zero = K.zero) (N : Nat) :
    O.le (K.mul (sq3 K d1 d2 d3) (K.add (K.mul (c24 K) (K.mul (K.add (K.add α α) (K.neg β)) (K.add (Hr K r (N + 1)) (K.neg K.one)))) (K.neg (Cs K α β))))
      (K.mul (c24 K) (cube K (fun a b c => K.mul (W a b c) (nt K d1 d2 d3 α β (K.add a y1) (K.add b y2) (K.add c y3))) (N + 1))) := by
  have t0 : O.le K.zero (tw K) := nn_add K O _ _ h1 h1
  have c0 := TwGrow.c240 K O h1
  have E0 : O.le K.zero (sq3 K d1 d2 d3) := nn_add K O _ _ (TwistGap.sq0 K O d1) (nn_add K O _ _ (TwistGap.sq0 K O d2) (TwistGap.sq0 K O d3))
  have m0 := O.mul_nonneg _ _ (c80 K O h1) (O.mul_nonneg _ _ b0 E0)
  have f1 : O.le K.one (fo K) := of_cert K O _ _ _ (nn_add K O _ _ h1 t0) (by
    unfold fo tw
    lib_ring)
  have nq : ∀ v : R, K.mul (c24 K) (K.neg v) = K.neg (K.mul (c24 K) v) := fun v => by
    generalize c24 K = c
    lib_ring
  have z1 : K.neg (K.zero : R) = K.zero := by lib_ring
  have sq1 : ∀ y, Hy K O y → O.le (K.mul (K.mul (tw K) (tw K)) (K.mul y y)) K.one := fun y h => by
    refine of_cert K O _ _ _ (O.mul_nonneg _ _ (to_sub K O _ _ h.1) (to_sub K O _ _ h.2)) ?_
    generalize tw K = t
    lib_ring
  have hy : O.le (sq3 K y1 y2 y3) K.one := by
    refine TwistDet.can K O (K.mul (tw K) (tw K)) _ _ (of_cert K O _ _ _ (nn_add K O _ _ h1 t0) (by
      unfold tw
      lib_ring)) ?_
    refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (to_sub K O _ _ (sq1 y1 h2)) (to_sub K O _ _ (sq1 y2 h3))) (nn_add K O _ _ (to_sub K O _ _ (sq1 y3 h4)) h1)) ?_
    unfold sq3 tw
    lib_ring
  have o0 : O.le (K.mul (c24 K) (K.neg (K.mul (c8 K) (K.mul β (sq3 K d1 d2 d3)))))
      (Orb2 K (fun a b c => K.mul (W a b c) (nt K d1 d2 d3 α β (K.add a y1) (K.add b y2) (K.add c y3))) K.zero K.zero K.zero) := by
    refine lb K O _ _ (fun a b c => a = K.zero ∧ b = K.zero ∧ c = K.zero) (fun a b c w => ⟨w.1, by rw [w.2.1, z1], w.2.2⟩) (fun a b c w => ⟨w.2.1, w.2.2, w.1⟩) (fun a b c w => ?_) _ _ _ ⟨rfl, rfl, rfl⟩
    show O.le _ (K.mul (W a b c) _)
    rw [w.1, w.2.1, w.2.2, W0]
    refine of_cert K O _ _ _ m0 ?_
    generalize nt K d1 d2 d3 α β (K.add K.zero y1) (K.add K.zero y2) (K.add K.zero y3) = v
    generalize K.mul (c8 K) (K.mul β (sq3 K d1 d2 d3)) = v'
    lib_ring
  have o1 : ∀ a b c, On K 0 a b c → O.le (K.mul (c24 K) (K.neg (K.mul (c8 K) (K.mul β (sq3 K d1 d2 d3)))))
      (Orb2 K (fun a b c => K.mul (W a b c) (nt K d1 d2 d3 α β (K.add a y1) (K.add b y2) (K.add c y3))) a b c) := fun a b c h => by
    have n1 : cN K (0 + 1) = K.one := by
      show K.add K.one K.zero = K.one
      lib_ring
    have ed : ∀ a, TwOnion.Ed K 0 a → E1 K a := fun a h => by
      unfold TwOnion.Ed at h
      rw [n1] at h
      exact h
    refine lb K O _ _ (P1 K) (fun a b c w => ?_) (fun a b c w => ?_) (fun a b c w => ?_) _ _ _ ?_
    · cases w with
      | inl w => exact Or.inl w
      | inr w =>
        cases w with
        | inl w => exact Or.inr (Or.inl (E1n K b w))
        | inr w => exact Or.inr (Or.inr w)
    · cases w with
      | inl w => exact Or.inr (Or.inr w)
      | inr w =>
        cases w with
        | inl w => exact Or.inl w
        | inr w => exact Or.inr (Or.inl w)
    · have l := one_le K O a b c w
      exact pt K O d1 d2 d3 α β h1 a0 b0 _ _ _ (S a b c) (W a b c) (hS a b c l).1 (hS a b c l).2 (far K O h1 a b c y1 y2 y3 w h2 h3 h4) (hW a b c l).1 (hW a b c l).2
    · cases h.2 with
      | inl w => exact Or.inl (ed a w)
      | inr w =>
        cases w with
        | inl w => exact Or.inr (Or.inl (ed b w))
        | inr w => exact Or.inr (Or.inr (ed c w))
  rw [nq] at o0
  have g := TwGrow.grow K O r hr r0 h1 d1 d2 d3 α β (K.mul (c24 K) (K.mul (c8 K) (K.mul β (sq3 K d1 d2 d3)))) a0 b0 D0 y1 y2 y3 hy S W hT
    (fun a b c l => hS a b c (O.le_trans _ _ _ f1 l)) (fun a b c l => hW a b c (O.le_trans _ _ _ f1 l)) _ rfl o0 (fun a b c h => by
      rw [← nq]
      exact o1 a b c h) N
  refine O.le_trans _ _ _ ?_ g
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (nn_add K O _ _ c0 t0) (O.mul_nonneg _ _ (TwGrow.er0 K O h1 α β a0 b0) E0)) (r0 N)) ?_
  unfold Cs
  generalize sq3 K d1 d2 d3 = E
  generalize er K α β = q
  generalize c24 K = c
  generalize c8 K = c'
  generalize Hr K r (N + 1) = s
  generalize r N = u
  generalize tw K = t
  lib_ring

end TwFirst
#print axioms TwFirst.E1n
#print axioms TwFirst.c80
#print axioms TwFirst.half
#print axioms TwFirst.sq_ge
#print axioms TwFirst.far
#print axioms TwFirst.one_le
#print axioms TwFirst.pt
#print axioms TwFirst.lb
#print axioms TwFirst.grow1
