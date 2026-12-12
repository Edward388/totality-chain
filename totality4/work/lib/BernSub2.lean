/-
  lib/BernSub2.lean — T46 shared library (G1894): the two-variable tensor Bernstein check with automatic bisection
  (quadtree). subOK2 rows mm r k L1 q1 L2 q2: the check on the box [L1/q, (L1+1)/q] × [L2/q', (L2+1)/q'] passes, or
  (k > 0 and) all four quarter boxes pass at depth k − 1. Soundness covers the box by the order (le_total), no floor needed.

    InI L qn x       L ≤ (qn+1)x ≤ L + 1
    half             InI L qn x ⇒ InI (2L) (2qn+1) x ∨ InI (2L+1) (2qn+1) x
    sub2_sound       subOK2 … ⇒ InI L1 qn1 x ⇒ InI L2 qn2 y ⇒ 0 ≤ Σ x^i A_i(y)
    sub2_unit        subOK2 rows mm r k 0 0 0 0 ⇒ 0 ≤ P(x, y) on [0, 1]²
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.BernBivIvl
import lib.BernSub

namespace LibBernSub2
open DetChain LibRing YMChain LibBernCheck LibBernInterval LibBernBiv LibBernBivIvl LibBernSub

def subOK2 (rows : List (List Int)) (mm r : Nat) : Nat → Int → Nat → Int → Nat → Bool
  | 0, L1, q1, L2, q2 => bivIvlOK rows mm r q1 0 L1 q2 0 L2
  | k + 1, L1, q1, L2, q2 => bivIvlOK rows mm r q1 0 L1 q2 0 L2 ||
      (subOK2 rows mm r k (2 * L1) (2 * q1 + 1) (2 * L2) (2 * q2 + 1) &&
       subOK2 rows mm r k (2 * L1 + 1) (2 * q1 + 1) (2 * L2) (2 * q2 + 1) &&
       subOK2 rows mm r k (2 * L1) (2 * q1 + 1) (2 * L2 + 1) (2 * q2 + 1) &&
       subOK2 rows mm r k (2 * L1 + 1) (2 * q1 + 1) (2 * L2 + 1) (2 * q2 + 1))

section
variable {R : Type} (K : CRing R) (O : ORing K) (h10 : K.one ≠ K.zero)

def InI (L : Int) (qn : Nat) (x : R) : Prop :=
  O.le K.zero (K.add (K.mul (castN K (qn + 1)) x) (K.neg (castZ K L))) ∧
  O.le K.zero (K.add (K.add (castZ K L) (castN K (0 + 1))) (K.neg (K.mul (castN K (qn + 1)) x)))

/-- **Halving an interval.** -/
theorem half (L : Int) (qn : Nat) (x : R) (hI : InI K O L qn x) :
    InI K O (2 * L) (2 * qn + 1) x ∨ InI K O (2 * L + 1) (2 * qn + 1) x := by
  obtain ⟨hlo, hhi⟩ := hI
  have eQ : castN K (2 * qn + 1 + 1) = K.add (castN K (qn + 1)) (castN K (qn + 1)) := by
    rw [show 2 * qn + 1 + 1 = 2 * (qn + 1) by lib_nat, LibFrob.castN_mul K]
    show K.mul (K.add K.one (K.add K.one K.zero)) _ = _
    generalize castN K (qn + 1) = c; lib_ring
  have eL2 : castZ K (2 * L) = K.add (castZ K L) (castZ K L) := by
    rw [LibCastZ.castZ_mul]; show K.mul (K.add K.one (K.add K.one K.zero)) _ = _
    generalize castZ K L = c; lib_ring
  have eL21 : castZ K (2 * L + 1) = K.add (K.add (castZ K L) (castZ K L)) (castN K 1) := by
    rw [LibCastZ.castZ_add, eL2]; rfl
  cases O.le_total (K.mul (castN K (2 * qn + 1 + 1)) x) (castZ K (2 * L + 1)) with
  | inl hle =>
    refine Or.inl ⟨?_, ?_⟩
    · rw [eQ, eL2]
      have d := dbl K O _ hlo
      rw [show K.add (K.add (K.mul (castN K (qn + 1)) x) (K.neg (castZ K L))) (K.add (K.mul (castN K (qn + 1)) x) (K.neg (castZ K L)))
          = K.add (K.mul (K.add (castN K (qn + 1)) (castN K (qn + 1))) x) (K.neg (K.add (castZ K L) (castZ K L))) by
        generalize castN K (qn + 1) = c; generalize castZ K L = l; lib_ring] at d
      exact d
    · have e := O.add_le_add _ _ _ _ hle (O.le_refl (K.neg (K.mul (castN K (2 * qn + 1 + 1)) x)))
      rw [eL21, show K.add (K.mul (castN K (2 * qn + 1 + 1)) x) (K.neg (K.mul (castN K (2 * qn + 1 + 1)) x)) = K.zero by
        generalize K.mul (castN K (2 * qn + 1 + 1)) x = y; lib_ring] at e
      rw [eL2]; exact e
  | inr hge =>
    refine Or.inr ⟨?_, ?_⟩
    · have e := O.add_le_add _ _ _ _ hge (O.le_refl (K.neg (castZ K (2 * L + 1))))
      rw [show K.add (castZ K (2 * L + 1)) (K.neg (castZ K (2 * L + 1))) = K.zero by
        generalize castZ K (2 * L + 1) = y; lib_ring] at e
      exact e
    · rw [eL21, eQ]
      have d := dbl K O _ hhi
      rw [show K.add (K.add (K.add (castZ K L) (castN K (0 + 1))) (K.neg (K.mul (castN K (qn + 1)) x)))
            (K.add (K.add (castZ K L) (castN K (0 + 1))) (K.neg (K.mul (castN K (qn + 1)) x)))
          = K.add (K.add (K.add (K.add (castZ K L) (castZ K L)) (castN K 1)) (castN K (0 + 1)))
            (K.neg (K.mul (K.add (castN K (qn + 1)) (castN K (qn + 1))) x)) by
        generalize castN K (qn + 1) = c; generalize castZ K L = l
        show K.add (K.add (K.add l (K.add K.one K.zero)) _) (K.add (K.add l (K.add K.one K.zero)) _)
          = K.add (K.add (K.add (K.add l l) (K.add K.one K.zero)) (K.add K.one K.zero)) _
        lib_ring] at d
      exact d

include h10 in
/-- **Quadtree bisection soundness.** -/
theorem sub2_sound (rows : List (List Int)) (mm r : Nat) : ∀ (k : Nat) (L1 : Int) (q1 : Nat) (L2 : Int) (q2 : Nat),
    subOK2 rows mm r k L1 q1 L2 q2 = true → ∀ x y : R, InI K O L1 q1 x → InI K O L2 q2 y → O.le K.zero (pev2 K rows x y)
  | 0, L1, q1, L2, q2, h, x, y, hx, hy => biv_ivl_sound K O h10 rows mm r q1 0 L1 q2 0 L2 h x y hx.1 hx.2 hy.1 hy.2
  | k + 1, L1, q1, L2, q2, h, x, y, hx, hy => by
    cases or_true h with
    | inl h1 => exact biv_ivl_sound K O h10 rows mm r q1 0 L1 q2 0 L2 h1 x y hx.1 hx.2 hy.1 hy.2
    | inr h2 =>
      obtain ⟨h23, h4⟩ := and_true' h2
      obtain ⟨h12, h3⟩ := and_true' h23
      obtain ⟨hA, hB⟩ := and_true' h12
      cases half K O L1 q1 x hx with
      | inl hx' =>
        cases half K O L2 q2 y hy with
        | inl hy' => exact sub2_sound rows mm r k _ _ _ _ hA x y hx' hy'
        | inr hy' => exact sub2_sound rows mm r k _ _ _ _ h3 x y hx' hy'
      | inr hx' =>
        cases half K O L2 q2 y hy with
        | inl hy' => exact sub2_sound rows mm r k _ _ _ _ hB x y hx' hy'
        | inr hy' => exact sub2_sound rows mm r k _ _ _ _ h4 x y hx' hy'

theorem inI_unit (x : R) (hx : O.le K.zero x) (hx1 : O.le K.zero (K.add K.one (K.neg x))) : InI K O 0 0 x := by
  refine ⟨?_, ?_⟩
  · rw [show K.add (K.mul (castN K (0 + 1)) x) (K.neg (castZ K 0)) = x by
      show K.add (K.mul (K.add K.one K.zero) x) (K.neg K.zero) = x; lib_ring]; exact hx
  · rw [show K.add (K.add (castZ K 0) (castN K (0 + 1))) (K.neg (K.mul (castN K (0 + 1)) x)) = K.add K.one (K.neg x) by
      show K.add (K.add K.zero (K.add K.one K.zero)) (K.neg (K.mul (K.add K.one K.zero) x)) = _; lib_ring]; exact hx1

include h10 in
/-- **0 ≤ P(x, y) on [0, 1]²** from the quadtree check at depth k. -/
theorem sub2_unit (rows : List (List Int)) (mm r k : Nat) (h : subOK2 rows mm r k 0 0 0 0 = true) (x y : R)
    (hx : O.le K.zero x) (hx1 : O.le K.zero (K.add K.one (K.neg x)))
    (hy : O.le K.zero y) (hy1 : O.le K.zero (K.add K.one (K.neg y))) : O.le K.zero (pev2 K rows x y) :=
  sub2_sound K O h10 rows mm r k 0 0 0 0 h x y (inI_unit K O x hx hx1) (inI_unit K O y hy hy1)

end

/-- Example: 16(x − 1/2)² + 16(y − 1/2)² + 1 = 16x² − 16x + 16y² − 16y + 9:
    the direct check fails, depth 1 passes. Rows: Σ x^i A_i(y). -/
example : subOK2 [[9, -16, 16], [-16], [16]] 2 0 0 0 0 0 0 = false := rfl
example : subOK2 [[9, -16, 16], [-16], [16]] 2 0 1 0 0 0 0 = true := rfl


/-- **Example: 0 ≤ 16x² − 16x + 16y² − 16y + 9 on [0, 1]²** (quadtree depth 1, one `rfl`). -/
theorem demo {R : Type} (K : CRing R) (O : ORing K) (h10 : K.one ≠ K.zero) (x y : R)
    (hx : O.le K.zero x) (hx1 : O.le K.zero (K.add K.one (K.neg x)))
    (hy : O.le K.zero y) (hy1 : O.le K.zero (K.add K.one (K.neg y))) :
    O.le K.zero (pev2 K [[9, -16, 16], [-16], [16]] x y) :=
  sub2_unit K O h10 _ 2 0 1 rfl x y hx hx1 hy hy1

end LibBernSub2

#print axioms LibBernSub2.half
#print axioms LibBernSub2.sub2_sound
#print axioms LibBernSub2.inI_unit
#print axioms LibBernSub2.sub2_unit
#print axioms LibBernSub2.demo
