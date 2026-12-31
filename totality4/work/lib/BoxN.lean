/-
  lib/BoxN.lean — T46 shared library (G1937): moving a box q·x_i = l_i + t_i (t_i ∈ [0, 1]) of [0, 1]^n-checks to any
  rational cell. With the homogenization P_h of P (degree d; P = P_h(x, 1) checked by identF) and
  Q = P_h(l + t, q) = substN es P_h, one has Q(t) = q^d·P(x), so Q ≥ 0 on [0, 1]^n gives P ≥ 0 on the cell.

    box_change     RelEnv q (dehomogenized values) (cell values), Q(t) ≥ 0, q > 0 ⇒ P(x) ≥ 0
    box_demo       4x² − 4x + 2 ≥ 0 for 1 ≤ 2x ≤ 2 via Q(t) = 4t² + 4
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HomogChange
import lib.BernNWrap
import lib.PsatzN

namespace LibBoxN
open DetChain LibRing YMChain LibBernInterval LibPolyN LibPolyNFast LibDegBound LibHomogChange LibPsatzN LibBernNWrap

section
variable {R : Type} (K : CRing R) (O : ORing K)

/-- **Cell change:** P(x) ≥ 0 from Q(t) = P_h(es(t)) ≥ 0 when es(t) = q·ds(x) coordinatewise and P = P_h ∘ ds. -/
theorem box_change (P Ph : PEN) (d : Nat) (hh : homogF d Ph = true) (ds es : List PEN) (hdeh : identF P (substN ds Ph) = true)
    (q : R) (hq : O.le K.zero q) (hq0 : q ≠ K.zero) (h10 : K.one ≠ K.zero) (xs ts : List R)
    (hrel : RelEnv K q (evs K xs ds) (evs K ts es)) (hQ : O.le K.zero (evalEN K ts (substN es Ph))) :
    O.le K.zero (evalEN K xs P) := by
  rw [eval_substN, homog_ratio K Ph d hh q _ _ hrel, ← eval_substN, ← identF_sound K _ _ hdeh xs] at hQ
  exact cancel_nn K O _ _ (LibChebPow.pw_nonneg K O _ hq d) (pw_pos K O h10 _ hq hq0 d) hQ

end

/-- P = 4x² − 4x + 2, P_h = 4x² − 4xw + 2w² -/
def P1 : PEN := .add (.add (.mul (.c 4) (.pow (.v 0) 2)) (.mul (.c (-4)) (.v 0))) (.c 2)
def P1h : PEN := .add (.add (.mul (.c 4) (.pow (.v 0) 2)) (.mul (.c (-4)) (.mul (.v 0) (.v 1)))) (.mul (.c 2) (.pow (.v 1) 2))

theorem P1h_homog : homogF 2 P1h = true := by decide +kernel
theorem P1_deh : identF P1 (substN [.v 0, .c 1] P1h) = true := by decide +kernel
/-- Q(t) = P_h(1 + t, 2) = 4t² + 4 has nonnegative coefficients. -/
theorem Q1_nn : nnF (substN [.add (.c 1) (.v 0), .c 2] P1h) = true := by decide +kernel

/-- **Example: 0 ≤ 4x² − 4x + 2 on the cell 1 ≤ 2x ≤ 2** (t = 2x − 1 ∈ [0, 1]). -/
theorem box_demo {R : Type} (K : CRing R) (O : ORing K) (h10 : K.one ≠ K.zero) (x t : R)
    (ht : O.le K.zero t) (hxt : K.add (castZ K 1) t = K.mul (castZ K 2) x) : O.le K.zero (evalEN K [x] P1) := by
  have h2 : O.le K.zero (castZ K 2) := LibLCHeat.castN_nonneg K O 2
  have h20 : castZ K 2 ≠ K.zero := castN_succ_ne K O h10 1
  refine box_change K O P1 P1h 2 P1h_homog [.v 0, .c 1] [.add (.c 1) (.v 0), .c 2] P1_deh (castZ K 2) h2 h20 h10 [x] [t]
    ⟨hxt, (show castZ K 2 = K.mul (castZ K 2) (castZ K 1) by show _ = K.mul _ (K.add K.one K.zero); generalize castZ K 2 = c; lib_ring), trivial⟩ ?_
  exact LibPolyNFast.nnF_sound K O _ Q1_nn [t] ⟨ht, trivial⟩

end LibBoxN

#print axioms LibBoxN.box_change
#print axioms LibBoxN.box_demo

#print axioms LibBoxN.P1h_homog
#print axioms LibBoxN.P1_deh
#print axioms LibBoxN.Q1_nn
