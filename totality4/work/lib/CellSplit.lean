/-
  lib/CellSplit.lean — T46 shared library (G1940b): splitting one variable of an n-variable check. With P_h homogeneous
  of degree d in the masked variables (the split variable x_i and the homogenizing variable w), q·x_i = l + t moves the
  cell [l/q, (l+1)/q] in x_i to t ∈ [0, 1]: Q = P_h(…, l + t, …, q) = q^d·P(…, x_i, …).

    halves           G for 2x = t and for 2x = 1 + t (t ∈ [0, 1]) ⇒ G for x ∈ [0, 1]   (G1941)
    split_change     evs ys es = scMask q mask (evs xs ds), Q(ys) ≥ 0, q > 0 ⇒ P(xs) ≥ 0
    split_demo       16x0² − 16x0 + 5 + x1 ≥ 0 on [0, 1]² (the full-box Bernstein coefficients are negative; both halves
                     x0 ∈ [0, 1/2], [1/2, 1] pass, joined by le_total)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.MaskHomog
import lib.BernNWrap
import lib.PsatzN

namespace LibCellSplit
open DetChain LibRing YMChain LibBernInterval LibPolyN LibPolyNFast LibDegBound LibMaskHomog LibPsatzN LibBernNWrap LibScaleCert

section
variable {R : Type} (K : CRing R) (O : ORing K)

/-- **Splitting one variable.** -/
theorem split_change (P Ph : PEN) (mask : List Bool) (d : Nat) (hh : homogMaskF mask d Ph = true) (ds es : List PEN)
    (hdeh : identF P (substN ds Ph) = true) (q : R) (hq : O.le K.zero q) (hq0 : q ≠ K.zero) (h10 : K.one ≠ K.zero)
    (xs ys : List R) (hrel : evs K ys es = scMask K q mask (evs K xs ds)) (hQ : O.le K.zero (evalEN K ys (substN es Ph))) :
    O.le K.zero (evalEN K xs P) := by
  rw [eval_substN, hrel, homog_mask_scale K Ph mask d hh q, ← eval_substN, ← identF_sound K _ _ hdeh xs] at hQ
  exact cancel_nn K O _ _ (LibChebPow.pw_nonneg K O _ hq d) (pw_pos K O h10 _ hq hq0 d) hQ

end

/-- P = 16x0² − 16x0 + 5 + x1; P_h = 16x0² − 16x0w + 5w² + x1w² (degree 2 in x0, w). -/
def P2 : PEN := .add (.add (.add (.mul (.c 16) (.pow (.v 0) 2)) (.mul (.c (-16)) (.v 0))) (.c 5)) (.v 1)
def P2h : PEN := .add (.add (.add (.mul (.c 16) (.pow (.v 0) 2)) (.mul (.c (-16)) (.mul (.v 0) (.v 2))))
  (.mul (.c 5) (.pow (.v 2) 2))) (.mul (.v 1) (.pow (.v 2) 2))
def ds2 : List PEN := [.v 0, .v 1, .c 1]
def esL : List PEN := [.v 0, .v 1, .c 2]
def esR : List PEN := [.add (.c 1) (.v 0), .v 1, .c 2]

theorem P2h_homog : homogMaskF [true, false, true] 2 P2h = true := by decide +kernel
theorem P2_deh : identF P2 (substN ds2 P2h) = true := by decide +kernel
/-- The full-box degree-(2, 1) Bernstein certificate fails. -/
theorem full_fails : scaledF 0 P2 (unitGens 2) [] = false := by decide +kernel
theorem left_ok : scaledF 0 (substN esL P2h) (unitGens 2)
    [(20, [0, 0, 2, 1]), (24, [0, 1, 2, 0]), (8, [1, 0, 1, 1]), (16, [1, 1, 1, 0]), (4, [2, 0, 0, 1]), (8, [2, 1, 0, 0])] = true := by
  decide +kernel
theorem right_ok : scaledF 0 (substN esR P2h) (unitGens 2)
    [(4, [0, 0, 2, 1]), (8, [0, 1, 2, 0]), (8, [1, 0, 1, 1]), (16, [1, 1, 1, 0]), (20, [2, 0, 0, 1]), (24, [2, 1, 0, 0])] = true := by
  decide +kernel

section
variable {R : Type} (K : CRing R) (O : ORing K)

/-- **Halves (G1941):** a statement true for 2x = t and for 2x = 1 + t (t ∈ [0, 1]) holds for x ∈ [0, 1]. -/
theorem halves (G : Prop) (x : R) (h0 : O.le K.zero x) (h1 : O.le x K.one)
    (hL : ∀ t, O.le K.zero t → O.le t K.one → K.mul (castZ K 2) x = t → G)
    (hR : ∀ t, O.le K.zero t → O.le t K.one → K.mul (castZ K 2) x = K.add (castZ K 1) t → G) : G := by
  have h2 : O.le K.zero (castZ K 2) := LibLCHeat.castN_nonneg K O 2
  have e2 : castZ K 2 = K.add K.one K.one := by show K.add K.one (K.add K.one K.zero) = _; lib_ring
  cases O.le_total (K.mul (castZ K 2) x) K.one with
  | inl hle => exact hL _ (O.mul_nonneg _ _ h2 h0) hle rfl
  | inr hge =>
    refine hR (K.add (K.mul (castZ K 2) x) (K.neg K.one)) ?_ ?_ ?_
    · have e := O.add_le_add _ _ _ _ hge (O.le_refl (K.neg K.one))
      rw [show K.add K.one (K.neg K.one) = K.zero by lib_ring] at e; exact e
    · have e := O.add_le_add _ _ _ _ h1 (O.le_refl x)
      have e' := O.add_le_add _ _ _ _ e (O.le_refl (K.neg K.one))
      rw [show K.add (K.add x x) (K.neg K.one) = K.add (K.mul (castZ K 2) x) (K.neg K.one) by rw [e2]; lib_ring,
        show K.add (K.add K.one x) (K.neg K.one) = x by lib_ring] at e'
      exact O.le_trans _ _ _ e' h1
    · show _ = K.add (K.add K.one K.zero) _; generalize K.mul (castZ K 2) x = y; lib_ring

end

/-- **Example: 0 ≤ 16x0² − 16x0 + 5 + x1 on [0, 1]²** by splitting x0 at 1/2. -/
theorem split_demo {R : Type} (K : CRing R) (O : ORing K) (h10 : K.one ≠ K.zero) (x0 x1 : R)
    (h0 : O.le K.zero x0) (h0' : O.le x0 K.one) (h1 : O.le K.zero x1) (h1' : O.le x1 K.one) :
    O.le K.zero (evalEN K [x0, x1] P2) := by
  have h2 : O.le K.zero (castZ K 2) := LibLCHeat.castN_nonneg K O 2
  have h20 : castZ K 2 ≠ K.zero := castN_succ_ne K O h10 1
  have eq1 : castZ K 2 = K.mul (castZ K 2) (castZ K 1) := by
    show castZ K 2 = K.mul (castZ K 2) (K.add K.one K.zero); generalize castZ K 2 = c; lib_ring
  refine halves K O _ x0 h0 h0' (fun t ht ht1 hx => ?_) (fun t ht ht1 hx => ?_)
  · refine split_change K O P2 P2h [true, false, true] 2 P2h_homog ds2 esL P2_deh (castZ K 2) h2 h20 h10 [x0, x1] [t, x1]
      (by show [t, x1, castZ K 2] = [K.mul (castZ K 2) x0, x1, K.mul (castZ K 2) (castZ K 1)]; rw [← eq1, hx]) ?_
    exact bern_unit_n K O h10 2 0 _ _ left_ok _ ⟨⟨ht, ht1⟩, ⟨h1, h1'⟩, trivial⟩
  · refine split_change K O P2 P2h [true, false, true] 2 P2h_homog ds2 esR P2_deh (castZ K 2) h2 h20 h10 [x0, x1] [t, x1]
      (by show [K.add (castZ K 1) t, x1, castZ K 2] = [K.mul (castZ K 2) x0, x1, K.mul (castZ K 2) (castZ K 1)]; rw [← eq1, hx]) ?_
    exact bern_unit_n K O h10 2 0 _ _ right_ok _ ⟨⟨ht, ht1⟩, ⟨h1, h1'⟩, trivial⟩

end LibCellSplit

#print axioms LibCellSplit.split_change
#print axioms LibCellSplit.halves
#print axioms LibCellSplit.split_demo

#print axioms LibCellSplit.P2h_homog
#print axioms LibCellSplit.P2_deh
#print axioms LibCellSplit.full_fails
#print axioms LibCellSplit.left_ok
#print axioms LibCellSplit.right_ok
