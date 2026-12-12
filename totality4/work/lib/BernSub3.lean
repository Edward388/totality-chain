/-
  lib/BernSub3.lean — T46 shared library (G1897–G1899): the three-variable tensor Bernstein check with automatic bisection
  (octree), and the bisection checks applied to two- and three-variable expressions directly.

    subOK3, sub3_sound, sub3_unit       octree bisection on [0, 1]³ (LibBernSub2.half for each variable)
    expr2_sub, expr2_pos_sub            0 ≤ e(x, y) (resp. 0 < e(x, y)) on [0, 1]² from subOK2 on toRows e (resp. the margin)
    expr3_sub, expr3_pos_sub            the same on [0, 1]³ from subOK3
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.BernSub2
import lib.ExprPos

namespace LibBernSub3
open DetChain LibRing YMChain LibBernCheck LibBernInterval LibBernBiv LibBernBivIvl LibBernSub LibBernSub2 LibBernTri
  LibBernTriIvl LibBernPos LibPolyExpr2 LibPolyExpr3 LibExprPos

def subOK3 (rows3 : List (List (List Int))) (m mm r : Nat) : Nat → Int → Nat → Int → Nat → Int → Nat → Bool
  | 0, L1, q1, L2, q2, L3, q3 => triIvlOK rows3 m mm r q1 0 L1 q2 0 L2 q3 0 L3
  | k + 1, L1, q1, L2, q2, L3, q3 => triIvlOK rows3 m mm r q1 0 L1 q2 0 L2 q3 0 L3 ||
      (subOK3 rows3 m mm r k (2 * L1) (2 * q1 + 1) (2 * L2) (2 * q2 + 1) (2 * L3) (2 * q3 + 1) &&
       subOK3 rows3 m mm r k (2 * L1 + 1) (2 * q1 + 1) (2 * L2) (2 * q2 + 1) (2 * L3) (2 * q3 + 1) &&
       subOK3 rows3 m mm r k (2 * L1) (2 * q1 + 1) (2 * L2 + 1) (2 * q2 + 1) (2 * L3) (2 * q3 + 1) &&
       subOK3 rows3 m mm r k (2 * L1 + 1) (2 * q1 + 1) (2 * L2 + 1) (2 * q2 + 1) (2 * L3) (2 * q3 + 1) &&
       subOK3 rows3 m mm r k (2 * L1) (2 * q1 + 1) (2 * L2) (2 * q2 + 1) (2 * L3 + 1) (2 * q3 + 1) &&
       subOK3 rows3 m mm r k (2 * L1 + 1) (2 * q1 + 1) (2 * L2) (2 * q2 + 1) (2 * L3 + 1) (2 * q3 + 1) &&
       subOK3 rows3 m mm r k (2 * L1) (2 * q1 + 1) (2 * L2 + 1) (2 * q2 + 1) (2 * L3 + 1) (2 * q3 + 1) &&
       subOK3 rows3 m mm r k (2 * L1 + 1) (2 * q1 + 1) (2 * L2 + 1) (2 * q2 + 1) (2 * L3 + 1) (2 * q3 + 1))

section
variable {R : Type} (K : CRing R) (O : ORing K) (h10 : K.one ≠ K.zero)

include h10 in
/-- **Octree bisection soundness.** -/
theorem sub3_sound (rows3 : List (List (List Int))) (m mm r : Nat) :
    ∀ (k : Nat) (L1 : Int) (q1 : Nat) (L2 : Int) (q2 : Nat) (L3 : Int) (q3 : Nat),
    subOK3 rows3 m mm r k L1 q1 L2 q2 L3 q3 = true → ∀ x y z : R, InI K O L1 q1 x → InI K O L2 q2 y → InI K O L3 q3 z →
    O.le K.zero (pev3 K rows3 x y z)
  | 0, L1, q1, L2, q2, L3, q3, h, x, y, z, hx, hy, hz =>
    tri_ivl_sound K O h10 rows3 m mm r q1 0 L1 q2 0 L2 q3 0 L3 h x y z hx.1 hx.2 hy.1 hy.2 hz.1 hz.2
  | k + 1, L1, q1, L2, q2, L3, q3, h, x, y, z, hx, hy, hz => by
    cases or_true h with
    | inl h1 => exact tri_ivl_sound K O h10 rows3 m mm r q1 0 L1 q2 0 L2 q3 0 L3 h1 x y z hx.1 hx.2 hy.1 hy.2 hz.1 hz.2
    | inr h2 =>
      obtain ⟨h7, h8⟩ := and_true' h2
      obtain ⟨h6, g7⟩ := and_true' h7
      obtain ⟨h5, g6⟩ := and_true' h6
      obtain ⟨h4, g5⟩ := and_true' h5
      obtain ⟨h3, g4⟩ := and_true' h4
      obtain ⟨h2', g3⟩ := and_true' h3
      obtain ⟨g1, g2⟩ := and_true' h2'
      have ih := fun L1' q1' L2' q2' L3' q3' (hh : subOK3 rows3 m mm r k L1' q1' L2' q2' L3' q3' = true) =>
        sub3_sound rows3 m mm r k L1' q1' L2' q2' L3' q3' hh x y z
      cases half K O L1 q1 x hx with
      | inl hx' =>
        cases half K O L2 q2 y hy with
        | inl hy' =>
          cases half K O L3 q3 z hz with
          | inl hz' => exact ih _ _ _ _ _ _ g1 hx' hy' hz'
          | inr hz' => exact ih _ _ _ _ _ _ g5 hx' hy' hz'
        | inr hy' =>
          cases half K O L3 q3 z hz with
          | inl hz' => exact ih _ _ _ _ _ _ g3 hx' hy' hz'
          | inr hz' => exact ih _ _ _ _ _ _ g7 hx' hy' hz'
      | inr hx' =>
        cases half K O L2 q2 y hy with
        | inl hy' =>
          cases half K O L3 q3 z hz with
          | inl hz' => exact ih _ _ _ _ _ _ g2 hx' hy' hz'
          | inr hz' => exact ih _ _ _ _ _ _ g6 hx' hy' hz'
        | inr hy' =>
          cases half K O L3 q3 z hz with
          | inl hz' => exact ih _ _ _ _ _ _ g4 hx' hy' hz'
          | inr hz' => exact ih _ _ _ _ _ _ h8 hx' hy' hz'

include h10 in
/-- **0 ≤ P(x, y, z) on [0, 1]³** from the octree check at depth k. -/
theorem sub3_unit (rows3 : List (List (List Int))) (m mm r k : Nat) (h : subOK3 rows3 m mm r k 0 0 0 0 0 0 = true) (x y z : R)
    (hx : O.le K.zero x) (hx1 : O.le K.zero (K.add K.one (K.neg x)))
    (hy : O.le K.zero y) (hy1 : O.le K.zero (K.add K.one (K.neg y)))
    (hz : O.le K.zero z) (hz1 : O.le K.zero (K.add K.one (K.neg z))) : O.le K.zero (pev3 K rows3 x y z) :=
  sub3_sound K O h10 rows3 m mm r k 0 0 0 0 0 0 h x y z (inI_unit K O x hx hx1) (inI_unit K O y hy hy1) (inI_unit K O z hz hz1)

include h10 in
/-- **0 ≤ e(x, y) on [0, 1]² by quadtree bisection (G1899).** -/
theorem expr2_sub (e : PE2) (mm r k : Nat) (h : subOK2 (toRows e) mm r k 0 0 0 0 = true) (x y : R)
    (hx : O.le K.zero x) (hx1 : O.le K.zero (K.add K.one (K.neg x)))
    (hy : O.le K.zero y) (hy1 : O.le K.zero (K.add K.one (K.neg y))) : O.le K.zero (evalE2 K e x y) := by
  rw [eval2_toRows]; exact sub2_unit K O h10 _ mm r k h x y hx hx1 hy hy1

include h10 in
/-- **0 < e(x, y) on [0, 1]² by quadtree bisection.** -/
theorem expr2_pos_sub (e : PE2) (N mm r k : Nat) (h : subOK2 (toRows (marginE2 e N)) mm r k 0 0 0 0 = true) (x y : R)
    (hx : O.le K.zero x) (hx1 : O.le K.zero (K.add K.one (K.neg x)))
    (hy : O.le K.zero y) (hy1 : O.le K.zero (K.add K.one (K.neg y))) :
    O.le K.zero (evalE2 K e x y) ∧ evalE2 K e x y ≠ K.zero := by
  have h0 := expr2_sub K O h10 _ mm r k h x y hx hx1 hy hy1
  rw [eval_marginE2] at h0
  exact pos_of_margin K O h10 _ N h0

include h10 in
/-- **0 ≤ e(x, y, z) on [0, 1]³ by octree bisection (G1897).** -/
theorem expr3_sub (e : PE3) (m mm r k : Nat) (h : subOK3 (toRows3 e) m mm r k 0 0 0 0 0 0 = true) (x y z : R)
    (hx : O.le K.zero x) (hx1 : O.le K.zero (K.add K.one (K.neg x)))
    (hy : O.le K.zero y) (hy1 : O.le K.zero (K.add K.one (K.neg y)))
    (hz : O.le K.zero z) (hz1 : O.le K.zero (K.add K.one (K.neg z))) : O.le K.zero (evalE3 K e x y z) := by
  rw [eval3_toRows3]; exact sub3_unit K O h10 _ m mm r k h x y z hx hx1 hy hy1 hz hz1

include h10 in
/-- **0 < e(x, y, z) on [0, 1]³ by octree bisection.** -/
theorem expr3_pos_sub (e : PE3) (N m mm r k : Nat) (h : subOK3 (toRows3 (marginE3 e N)) m mm r k 0 0 0 0 0 0 = true)
    (x y z : R) (hx : O.le K.zero x) (hx1 : O.le K.zero (K.add K.one (K.neg x)))
    (hy : O.le K.zero y) (hy1 : O.le K.zero (K.add K.one (K.neg y)))
    (hz : O.le K.zero z) (hz1 : O.le K.zero (K.add K.one (K.neg z))) :
    O.le K.zero (evalE3 K e x y z) ∧ evalE3 K e x y z ≠ K.zero := by
  have h0 := expr3_sub K O h10 _ m mm r k h x y z hx hx1 hy hy1 hz hz1
  rw [eval_marginE3] at h0
  exact pos_of_margin K O h10 _ N h0

end

/-- 4(2x − 1)² + 4(2y − 1)² + 4(2z − 1)² + 1 (the direct check fails; depth 1 passes). -/
def ex3s : PE3 :=
  .add (.add (.add (.mul (.c 4) (.pow (.add (.mul (.c 2) .X) (.c (-1))) 2)) (.mul (.c 4) (.pow (.add (.mul (.c 2) .Y) (.c (-1))) 2)))
    (.mul (.c 4) (.pow (.add (.mul (.c 2) .Z) (.c (-1))) 2))) (.c 1)

example : subOK3 (toRows3 ex3s) 2 2 0 0 0 0 0 0 0 0 = false := rfl

/-- **Example: 0 < 4(2x − 1)² + 4(2y − 1)² + 4(2z − 1)² + 1 on [0, 1]³** (octree depth 1, one `rfl`). -/
theorem demo {R : Type} (K : CRing R) (O : ORing K) (h10 : K.one ≠ K.zero) (x y z : R)
    (hx : O.le K.zero x) (hx1 : O.le K.zero (K.add K.one (K.neg x)))
    (hy : O.le K.zero y) (hy1 : O.le K.zero (K.add K.one (K.neg y)))
    (hz : O.le K.zero z) (hz1 : O.le K.zero (K.add K.one (K.neg z))) : O.le K.zero (evalE3 K ex3s x y z) :=
  expr3_sub K O h10 ex3s 2 2 0 1 rfl x y z hx hx1 hy hy1 hz hz1

end LibBernSub3

#print axioms LibBernSub3.sub3_sound
#print axioms LibBernSub3.sub3_unit
#print axioms LibBernSub3.expr2_sub
#print axioms LibBernSub3.expr2_pos_sub
#print axioms LibBernSub3.expr3_sub
#print axioms LibBernSub3.expr3_pos_sub
#print axioms LibBernSub3.demo
