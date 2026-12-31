/-
  ym/BumpIn — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, part 12): the bump of the Haar sum in the coordinates of
  Cayley.
    sN_in, s3_in   the sum of a function ≥ 0 over a part of a grid, moved by a whole number of steps, is at most the sum over the grid
    ha_ga    (1 + re (u(v) u(v')*))/2 = 1 − |v − v'|² i i', exactly (from ym/CayLink)
    in_lo    (1 − |v − v'|²)^M ≤ ((1 + re)/2)^M
    in_up    ((1 + re)/2)^M ≤ (1 − |μ (v − v')|²)^M for |v|², |v'|² ≤ r and 0 ≤ μ, μ (1 + r) ≤ 1
  So the bump ((1 + re x y*)/2)^M, which is a polynomial on the group and depends on x y* only, lies on the small fields between two bumps of
  ym/GridBump whose widths differ by the factor μ.  The sum over the grid outside the small fields is not treated here.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GridBump
import ym.CayLink

namespace BumpIn

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open BlockSum GridCmp GridBump CayLink
open TwistGap (V3 H4 nr)
open StepCost (S)

/-! ## a part of a grid -/

theorem sN_nn (f : Nat → Q) (f0 : ∀ i, ratO.le ratR.zero (f i)) : ∀ n, ratO.le ratR.zero (sN ratR f n)
  | 0 => ratO.le_refl _
  | n + 1 => nn_add ratR ratO _ _ (sN_nn f f0 n) (f0 n)

theorem sN_in (f : Nat → Q) (f0 : ∀ i, ratO.le ratR.zero (f i)) (t n r : Nat) : ratO.le (sN ratR (fun i => f (t + i)) n) (sN ratR f (t + n + r)) := by
  rw [sN_ad, sN_ad]
  have a := sN_nn f f0 t
  have b := sN_nn (fun i => f (t + n + i)) (fun _ => f0 _) r
  exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a b) (by lib_ring)

/-- **a part of a grid in three coordinates**, the same size n and the same grid for each coordinate -/
theorem s3_in (F : Nat → Nat → Nat → Q) (F0 : ∀ a b c, ratO.le ratR.zero (F a b c)) (t1 t2 t3 n r1 r2 r3 N : Nat)
    (e1 : t1 + n + r1 = N) (e2 : t2 + n + r2 = N) (e3 : t3 + n + r3 = N) :
    ratO.le (GridCmp.s3 ratR (fun a b c => F (t1 + a) (t2 + b) (t3 + c)) n) (GridCmp.s3 ratR F N) := by
  have g3 : ∀ a b, ratO.le (sN ratR (fun c => F a b (t3 + c)) n) (sN ratR (fun c => F a b c) N) := fun a b => by
    rw [← e3]
    exact sN_in (fun c => F a b c) (F0 a b) t3 n r3
  have g2 : ∀ a, ratO.le (sN ratR (fun b => sN ratR (fun c => F a (t2 + b) (t3 + c)) n) n) (sN ratR (fun b => sN ratR (fun c => F a b c) N) N) := fun a => by
    refine ratO.le_trans _ _ _ (sN_mo ratR ratO _ _ n (fun b _ => g3 a (t2 + b))) ?_
    have k := sN_in (fun b => sN ratR (fun c => F a b c) N) (fun b => sN_nn _ (F0 a b) N) t2 n r2
    rw [e2] at k
    exact k
  refine ratO.le_trans _ _ _ (sN_mo ratR ratO _ _ n (fun a _ => g2 (t1 + a))) ?_
  have k := sN_in (fun a => sN ratR (fun b => sN ratR (fun c => F a b c) N) N) (fun a => sN_nn _ (fun b => sN_nn _ (F0 a b) N) N) t1 n r1
  rw [e1] at k
  exact k

/-! ## the bump of the group -/

/-- (1 + re (u u'*))/2 -/
def ha (h : Q) (u u' : H4 Q) : Q := ratR.mul h (ratR.add ratR.one (S ratR u u'))

theorem ha_ga (h : Q) (hh : ratR.add h h = ratR.one) (v v' : V3 Q) (i i' : Q) (e : ratR.mul (sv ratR v) i = ratR.one) (e' : ratR.mul (sv ratR v') i' = ratR.one) :
    ha h (cy ratR v i) (cy ratR v' i') = ratR.add ratR.one (ratR.neg (ratR.mul (ratR.mul i i') (nr ratR (df ratR v v')))) := by
  have a := cy_two ratR v v' i i' e e'
  unfold ha
  generalize S ratR (cy ratR v i) (cy ratR v' i') = s at a ⊢
  generalize nr ratR (df ratR v v') = n at a ⊢
  have b : ratR.mul h (ratR.add ratR.one s) = ratR.add (ratR.add h h) (ratR.neg (ratR.mul h (ratR.add ratR.one (ratR.neg s)))) := by lib_ring
  rw [b, a, hh]
  have c : ratR.mul h (ratR.mul (ratR.mul i i') (ratR.add n n)) = ratR.mul (ratR.add h h) (ratR.mul (ratR.mul i i') n) := by lib_ring
  rw [c, hh, ratR.one_mul]

theorem pw_m (a b : Q) (a0 : ratO.le ratR.zero a) (h : ratO.le a b) : ∀ M, ratO.le (PolyCut.pw ratR a M) (PolyCut.pw ratR b M) ∧ ratO.le ratR.zero (PolyCut.pw ratR a M)
  | 0 => ⟨ratO.le_refl _, LimLe.one_pos.1⟩
  | M + 1 => by
    obtain ⟨i, j⟩ := pw_m a b a0 h M
    refine ⟨?_, ratO.mul_nonneg _ _ a0 j⟩
    show ratO.le (ratR.mul a (PolyCut.pw ratR a M)) (ratR.mul b (PolyCut.pw ratR b M))
    generalize PolyCut.pw ratR a M = A at i j ⊢
    generalize PolyCut.pw ratR b M = B at i ⊢
    have b0 := ratO.le_trans _ _ _ a0 h
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ h) j) (ratO.mul_nonneg _ _ b0 (to_sub ratR ratO _ _ i))) (by lib_ring)

theorem ga_nr (d : V3 Q) (μ : Q) : ga (ratR.mul μ d.x) (ratR.mul μ d.y) (ratR.mul μ d.z) = ratR.add ratR.one (ratR.neg (ratR.mul (ratR.mul μ μ) (nr ratR d))) := by
  unfold ga
  rw [nr_e]
  lib_ring

section
variable (h : Q) (hh : ratR.add h h = ratR.one) (v v' : V3 Q) (i i' : Q) (i0 : ratO.le ratR.zero i) (i0' : ratO.le ratR.zero i')
  (e : ratR.mul (sv ratR v) i = ratR.one) (e' : ratR.mul (sv ratR v') i' = ratR.one) (n1 : ratO.le (nr ratR (df ratR v v')) ratR.one)

include hh i0 i0' e e' n1 in
/-- **from below** -/
theorem in_lo (M : Nat) : ratO.le (bp M (df ratR v v').x (df ratR v v').y (df ratR v v').z) (PolyCut.pw ratR (ha h (cy ratR v i) (cy ratR v' i')) M) := by
  have g := ga_nr (df ratR v v') ratR.one
  rw [ratR.one_mul, ratR.one_mul, ratR.one_mul, ratR.one_mul, ratR.one_mul] at g
  unfold bp
  rw [g, ha_ga h hh v v' i i' e e']
  have n0 := nr_nn ratR ratO (df ratR v v')
  have k := mul_le1 ratR ratO i i' i0' (i_le ratR ratO v i i0 e) (i_le ratR ratO v' i' i0' e')
  generalize nr ratR (df ratR v v') = n at n0 n1 ⊢
  generalize ratR.mul i i' = j at k ⊢
  exact (pw_m _ _ (to_sub ratR ratO _ _ n1) (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ k) n0) (by lib_ring)) M).1

include hh i0 i0' e e' n1 in
/-- **from above** -/
theorem in_up (M : Nat) (r μ : Q) (hr : ratO.le (nr ratR v) r) (hr' : ratO.le (nr ratR v') r) (m0 : ratO.le ratR.zero μ)
    (m1 : ratO.le (ratR.mul μ (ratR.add ratR.one r)) ratR.one) :
    ratO.le (PolyCut.pw ratR (ha h (cy ratR v i) (cy ratR v' i')) M)
      (bp M (ratR.mul μ (df ratR v v').x) (ratR.mul μ (df ratR v v').y) (ratR.mul μ (df ratR v v').z)) := by
  have mi : ∀ (w : V3 Q) (j : Q), ratO.le ratR.zero j → ratR.mul (sv ratR w) j = ratR.one → ratO.le (nr ratR w) r → ratO.le μ j := fun w j j0 ej hw => by
    have a := to_sub ratR ratO _ _ m1
    have b := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ m0 (to_sub ratR ratO _ _ hw)) j0
    have c := ratO.mul_nonneg _ _ a j0
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ c b) ?_
    have s : ratR.add (ratR.mul (ratR.add ratR.one (ratR.neg (ratR.mul μ (ratR.add ratR.one r)))) j) (ratR.mul (ratR.mul μ (ratR.add r (ratR.neg (nr ratR w)))) j) =
        ratR.add j (ratR.neg (ratR.mul μ (ratR.mul (sv ratR w) j))) := by
      unfold sv
      generalize nr ratR w = n
      lib_ring
    rw [s, ej]
    lib_ring
  have p := mi v i i0 e hr
  have q := mi v' i' i0' e' hr'
  unfold bp
  rw [ga_nr, ha_ga h hh v v' i i' e e']
  have n0 := nr_nn ratR ratO (df ratR v v')
  have k := mul_le1 ratR ratO i i' i0' (i_le ratR ratO v i i0 e) (i_le ratR ratO v' i' i0' e')
  have t : ratO.le (ratR.mul μ μ) (ratR.mul i i') :=
    of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ p) i0') (ratO.mul_nonneg _ _ m0 (to_sub ratR ratO _ _ q))) (by lib_ring)
  generalize nr ratR (df ratR v v') = n at n0 n1 ⊢
  generalize ratR.mul i i' = j at k t ⊢
  refine (pw_m _ _ ?_ ?_ M).1
  · exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ n1) (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ k) n0)) (by lib_ring)
  · exact of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ t) n0) (by lib_ring)
end

end BumpIn
#print axioms BumpIn.sN_nn
#print axioms BumpIn.sN_in
#print axioms BumpIn.s3_in
#print axioms BumpIn.ha_ga
#print axioms BumpIn.pw_m
#print axioms BumpIn.ga_nr
#print axioms BumpIn.in_lo
#print axioms BumpIn.in_up
