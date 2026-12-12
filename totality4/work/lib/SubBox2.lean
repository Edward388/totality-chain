/-
  lib/SubBox2.lean — T46 shared library (G1896): bisection checks starting from an arbitrary rational interval
  L/q ≤ x ≤ (L + s)/q, covered by the s unit cells [(L + j)/q, (L + j + 1)/q] (order ladder by le_total, no floor).

    InW L qn sn x        L ≤ (qn+1)x ≤ L + sn + 1
    cellsOK f L sn       f L ∧ f (L+1) ∧ … ∧ f (L+sn)
    cells_sound          cellsOK f L sn ⇒ InW L qn sn x ⇒ ∃ L', f L' ∧ InI L' qn x
    sub1_box             1 variable: subOK on every cell ⇒ 0 ≤ Σ a_i x^i on the interval
    sub2_box             2 variables: subOK2 on every cell pair ⇒ 0 ≤ P(x, y) on the box
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.BernSub2

namespace LibSubBox2
open DetChain LibRing YMChain LibBernCheck LibBernInterval LibBernBiv LibBernSub LibBernSub2

def cellsOK (f : Int → Bool) : Int → Nat → Bool
  | L, 0 => f L
  | L, sn + 1 => f L && cellsOK f (L + 1) sn

section
variable {R : Type} (K : CRing R) (O : ORing K) (h10 : K.one ≠ K.zero)

def InW (L : Int) (qn sn : Nat) (x : R) : Prop :=
  O.le K.zero (K.add (K.mul (castN K (qn + 1)) x) (K.neg (castZ K L))) ∧
  O.le K.zero (K.add (K.add (castZ K L) (castN K (sn + 1))) (K.neg (K.mul (castN K (qn + 1)) x)))

/-- **Covering an interval by unit cells.** -/
theorem cells_sound (f : Int → Bool) (qn : Nat) (x : R) : ∀ (sn : Nat) (L : Int), cellsOK f L sn = true →
    InW K O L qn sn x → ∃ L', f L' = true ∧ InI K O L' qn x
  | 0, L, h, hw => ⟨L, h, hw⟩
  | sn + 1, L, h, hw => by
    obtain ⟨h1, h2⟩ := and_true' h
    have eL1 : castZ K (L + 1) = K.add (castZ K L) (castN K 1) := by rw [LibCastZ.castZ_add]; rfl
    cases O.le_total (K.mul (castN K (qn + 1)) x) (castZ K (L + 1)) with
    | inl hle =>
      refine ⟨L, h1, hw.1, ?_⟩
      have e := O.add_le_add _ _ _ _ hle (O.le_refl (K.neg (K.mul (castN K (qn + 1)) x)))
      rw [eL1, show K.add (K.mul (castN K (qn + 1)) x) (K.neg (K.mul (castN K (qn + 1)) x)) = K.zero by
        generalize K.mul (castN K (qn + 1)) x = y; lib_ring] at e
      exact e
    | inr hge =>
      refine cells_sound f qn x sn (L + 1) h2 ⟨?_, ?_⟩
      · have e := O.add_le_add _ _ _ _ hge (O.le_refl (K.neg (castZ K (L + 1))))
        rw [show K.add (castZ K (L + 1)) (K.neg (castZ K (L + 1))) = K.zero by
          generalize castZ K (L + 1) = y; lib_ring] at e
        exact e
      · have e := hw.2
        rw [eL1]
        rw [show K.add (K.add (castZ K L) (castN K (sn + 1 + 1))) (K.neg (K.mul (castN K (qn + 1)) x))
            = K.add (K.add (K.add (castZ K L) (castN K 1)) (castN K (sn + 1))) (K.neg (K.mul (castN K (qn + 1)) x)) by
          show K.add (K.add (castZ K L) (K.add K.one (castN K (sn + 1)))) _ = K.add (K.add (K.add (castZ K L) (K.add K.one K.zero)) _) _
          generalize castZ K L = l; generalize castN K (sn + 1) = c; generalize K.mul (castN K (qn + 1)) x = w; lib_ring] at e
        exact e

include h10 in
/-- **One variable:** bisection on every unit cell ⇒ 0 ≤ Σ a_i x^i on L/q ≤ x ≤ (L + sn + 1)/q. -/
theorem sub1_box (a : List Int) (r k qn sn : Nat) (L : Int)
    (h : cellsOK (fun L' => subOK a r k L' (qn + 1)) L sn = true) (x : R) (hw : InW K O L qn sn x) :
    O.le K.zero (pev K a x) := by
  obtain ⟨L', h1, hI⟩ := cells_sound K O _ qn x sn L h hw
  exact sub_sound K O h10 a r k L' qn h1 x hI.1 hI.2

include h10 in
/-- **Two variables:** quadtree bisection on every pair of unit cells ⇒ 0 ≤ P(x, y) on the rational box. -/
theorem sub2_box (rows : List (List Int)) (mm r k qn1 sn1 : Nat) (L1 : Int) (qn2 sn2 : Nat) (L2 : Int)
    (h : cellsOK (fun L1' => cellsOK (fun L2' => subOK2 rows mm r k L1' qn1 L2' qn2) L2 sn2) L1 sn1 = true) (x y : R)
    (hx : InW K O L1 qn1 sn1 x) (hy : InW K O L2 qn2 sn2 y) : O.le K.zero (pev2 K rows x y) := by
  obtain ⟨L1', h1, hI1⟩ := cells_sound K O _ qn1 x sn1 L1 h hx
  obtain ⟨L2', h2, hI2⟩ := cells_sound K O _ qn2 y sn2 L2 h1 hy
  exact sub2_sound K O h10 rows mm r k L1' qn1 L2' qn2 h2 x y hI1 hI2

end

/-- Example: 16x² − 16x + 16y² − 16y + 9 ≥ 0 on [0, 2]², covered by 2 × 2 unit cells (q = 1). -/
example : cellsOK (fun L1' => cellsOK (fun L2' => LibBernSub2.subOK2 [[9, -16, 16], [-16], [16]] 2 0 1 L1' 0 L2' 0) 0 1) 0 1 = true :=
  rfl

end LibSubBox2

#print axioms LibSubBox2.cells_sound
#print axioms LibSubBox2.sub1_box
#print axioms LibSubBox2.sub2_box
