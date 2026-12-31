/-
  ym/GridFit — T45, CL1-b3 (Band0, region of BandP, step 47m-15ds): **a grid which covers the support is long enough**.
  In ym/PivGrid (fit2) the length X of the grid grows with the precision.  The weight is 0 where q x² ≥ R², so points outside the support add nothing.
    z0      the weight is 0 there
    ext     **a grid which covers [−X, X], q X² ≥ R², has the same sum as every longer one**
    fit3    the statement of fit2 with any X with R² ≤ q₀ X²
  The numbers of ym/CellLat need this X: the cells of the doubled box have at least this size.  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.PivGrid
import ym.PickTw

namespace GridFit

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open SU2Char (cN)
open YMChain (Pos)
open BlockSum (sN sN_ad)
open LinkIntegral (pwR)
open PivOne (Sq ar gq)
open PivFit (o1)

theorem s0 (f : Nat → Q) : ∀ n, (∀ i, i < n → f i = ratR.zero) → sN ratR f n = ratR.zero
  | 0, _ => rfl
  | n + 1, h => by
    show ratR.add (sN ratR f n) (f n) = ratR.zero
    rw [s0 f n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]
    lib_ring
theorem sc (f g : Nat → Q) : ∀ n, (∀ i, f i = g i) → sN ratR f n = sN ratR g n
  | 0, _ => rfl
  | n + 1, h => by
    show ratR.add (sN ratR f n) (f n) = ratR.add (sN ratR g n) (g n)
    rw [sc f g n h, h n]

section
variable (R i : Q) (i0 : ratO.le ratR.zero i) (hi : ratR.mul i (ratR.mul R R) = ratR.one) (M : Nat)

include i0 hi in
theorem z0 (q x : Q) (h : ratO.le (ratR.mul R R) (ratR.mul q (ratR.mul x x))) : gq i M q x = ratR.zero := by
  have t : ratO.le (ratR.add ratR.one (ratR.neg (ratR.mul i (ratR.mul q (ratR.mul x x))))) ratR.zero := by
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ i0 (to_sub ratR ratO _ _ h)) ?_
    rw [← hi]
    lib_ring
  unfold PivOne.gq
  rw [GauWei.ps_0 _ t]
  show ratR.mul (pwR ratR ratR.zero M) ratR.zero = ratR.zero
  generalize pwR ratR ratR.zero M = z
  lib_ring

variable (h q X : Q) (h0 : ratO.le ratR.zero h) (q0 : ratO.le ratR.zero q) (X0 : ratO.le ratR.zero X) (hX : ratO.le (ratR.mul R R) (ratR.mul q (ratR.mul X X)))

include i0 hi q0 X0 hX in
theorem z1 (x : Q) (a : ratO.le X x ∨ ratO.le x (ratR.neg X)) : gq i M q x = ratR.zero := by
  refine z0 R i i0 hi M q x (ratO.le_trans _ _ _ hX (ExpProdTail.mul_le_l ratR ratO _ q0 ?_))
  cases a with
  | inl a =>
    have d := to_sub ratR ratO _ _ a
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (TwistGap.sq0 ratR ratO (ratR.add x (ratR.neg X))) (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ X0 d) (ratO.mul_nonneg _ _ X0 d))) (by lib_ring)
  | inr a =>
    have d := to_sub ratR ratO _ _ a
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (TwistGap.sq0 ratR ratO (ratR.add (ratR.neg X) (ratR.neg x))) (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ X0 d) (ratO.mul_nonneg _ _ X0 d))) (by lib_ring)

include i0 hi h0 q0 X0 hX in
/-- **a longer grid** -/
theorem ext (x : Q) (n a b : Nat) (c1 : ratO.le x (ratR.neg X)) (c2 : ratO.le X (ratR.add x (ratR.mul (cN ratR n) h))) :
    Sq i M h q (ratR.add x (ratR.neg (ratR.mul (cN ratR a) h))) (a + n + b) = Sq i M h q x n := by
  unfold PivOne.Sq
  rw [sN_ad, sN_ad]
  have e1 := s0 (fun k => gq i M q (ratR.add (ratR.add x (ratR.neg (ratR.mul (cN ratR a) h))) (ratR.mul (cN ratR k) h))) a (fun k hk => by
    refine z1 R i i0 hi M q X q0 X0 hX _ (Or.inr ?_)
    have d := ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ (PickTw.cN_mo k a (Nat.le_of_lt hk))) h0
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ c1) d) (by lib_ring))
  have e3 := s0 (fun k => gq i M q (ratR.add (ratR.add x (ratR.neg (ratR.mul (cN ratR a) h))) (ratR.mul (cN ratR (a + n + k)) h))) b (fun k _ => by
    refine z1 R i i0 hi M q X q0 X0 hX _ (Or.inl ?_)
    rw [SU2Char.cN_add, SU2Char.cN_add]
    have d := ratO.mul_nonneg _ _ (SU2CharExp.cN_nn ratR ratO o1 k) h0
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ c2) d) (by lib_ring))
  have e2 := sc (fun k => gq i M q (ratR.add (ratR.add x (ratR.neg (ratR.mul (cN ratR a) h))) (ratR.mul (cN ratR (a + k)) h))) (fun k => gq i M q (ratR.add x (ratR.mul (cN ratR k) h))) n (fun k => by
    refine congrArg (gq i M q) ?_
    rw [SU2Char.cN_add]
    lib_ring)
  rw [e1, e2, e3]
  generalize sN ratR (fun k => gq i M q (ratR.add x (ratR.mul (cN ratR k) h))) n = z
  lib_ring
end

/-- **fit2 with a length which only covers the support** -/
theorem fit3 (R : Q) (Rp : Pos ratR ratO R) (i : Q) (i0 : ratO.le ratR.zero i) (hi : ratR.mul i (ratR.mul R R) = ratR.one) (M : Nat)
    (q0 q1 ε h1 : Q) (p0 : Pos ratR ratO q0) (p1 : ratO.le ratR.zero q1) (pε : Pos ratR ratO ε) (ph : Pos ratR ratO h1) (X : Q) (X0 : ratO.le ratR.zero X) (hX : ratO.le (ratR.mul R R) (ratR.mul q0 (ratR.mul X X))) :
    ∃ h l, Pos ratR ratO h ∧ ratO.le h h1 ∧ Pos ratR ratO l ∧
      (∀ q, ratO.le q0 q → ratO.le q q1 → ∃ u, ratO.le ratR.zero u ∧ (∀ x n, ratO.le (Sq i M h q x n) u) ∧ ratO.le (ratR.mul (ratR.mul u u) q) (ratR.mul (ratR.add ratR.one ε) l)) ∧
      (∀ q, ratO.le q0 q → ratO.le q q1 → ∃ v, ratO.le ratR.zero v ∧ (∀ x n, ratO.le x (ratR.neg X) → ratO.le X (ratR.add x (ratR.mul (cN ratR n) h)) → ratO.le v (Sq i M h q x n)) ∧ ratO.le l (ratR.mul (ratR.mul v v) q)) := by
  obtain ⟨h, X', l, a1, a2, a3, a4, a5, a6⟩ := PivGrid.fit2 R Rp i i0 hi M q0 q1 ε h1 p0 p1 pε ph
  refine ⟨h, l, a1, a2, a4, a5, fun q hq hq' => ?_⟩
  obtain ⟨v, v0, v1, v2⟩ := a6 q hq hq'
  obtain ⟨a, ha⟩ := ar h X' a1
  refine ⟨v, v0, fun x n c1 c2 => ?_, v2⟩
  have hX' : ratO.le (ratR.mul R R) (ratR.mul q (ratR.mul X X)) := ratO.le_trans _ _ _ hX (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ hq) (TwistGap.sq0 ratR ratO X)) (by lib_ring))
  have e := ext R i i0 hi M h q X a1.1 (ratO.le_trans _ _ _ p0.1 hq) X0 hX' x n a a c1 c2
  have k := v1 (ratR.add x (ratR.neg (ratR.mul (cN ratR a) h))) (a + n + a)
    (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ c1) X0) (to_sub ratR ratO _ _ ha)) (by
      generalize ratR.mul (cN ratR a) h = z
      lib_ring))
    (by
      rw [SU2Char.cN_add, SU2Char.cN_add]
      refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ c2) X0) (to_sub ratR ratO _ _ ha)) ?_
      generalize cN ratR a = z
      generalize cN ratR n = y
      lib_ring)
  rw [e] at k
  exact k

end GridFit
#print axioms GridFit.s0
#print axioms GridFit.sc
#print axioms GridFit.z0
#print axioms GridFit.z1
#print axioms GridFit.ext
#print axioms GridFit.fit3
