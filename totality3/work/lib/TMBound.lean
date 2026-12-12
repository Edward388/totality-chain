/-
  lib/TMBound.lean — T46 shared library, cycle 93: upper/lower enclosures from Taylor models.

  If Rep f (c :: p) r w (|s| ≤ w) of LibTM holds, then
    rep_lower      c − (w · nb p w + r) ≤ f(s)
    rep_upper      f(s) ≤ c + (w · nb p w + r)
    rep_pos        c ≥ w · nb p w + r ⇒ f(s) ≥ 0
  (the final comparison "u_n V₀^lo ≥ V_n^hi D" in agent3's plan compares upper/lower enclosures; the integer version via intAbs and int_total of LibTMInt.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TMInt

namespace LibTMB
open DetChain LibRing LibCS LibGron LibCauchy LibPoly LibTM

variable {R : Type} (K : CRing R) (P : Pos K) (htot : ∀ x, P.nn x ∨ P.nn (K.neg x)) (Ab : Abs K P)

include htot in
theorem tail_close {w s : R} (hw : P.nn w) (hs : Close K P w s K.zero) (p : List R) :
    Close K P (K.mul w (nb K P Ab p w)) (K.mul s (ev K p s)) K.zero :=
  close_mul_tot K P htot hs (ev_bound K P htot Ab hw hs p) (nb_nn K P Ab hw p)

include htot in
/-- **Upper/lower enclosure.** -/
theorem rep_bracket {f : R → R} {c : R} {p : List R} {r w s : R} (hw : P.nn w)
    (hf : Rep K P f (c :: p) r w) (hs : Close K P w s K.zero) :
    le K P (K.add c (K.neg (K.add (K.mul w (nb K P Ab p w)) r))) (f s) ∧
    le K P (f s) (K.add c (K.add (K.mul w (nb K P Ab p w)) r)) := by
  have h1 := hf s hs
  have h2 := tail_close K P htot Ab hw hs p
  have ⟨a1, a2⟩ := unfold_close K P h2
  -- h1: |f s − (c + s·ev p s)| ≤ r
  have b1 : P.nn (sub K r (sub K (f s) (K.add c (K.mul s (ev K p s))))) := h1.1
  have b2 : P.nn (sub K r (sub K (K.add c (K.mul s (ev K p s))) (f s))) := h1.2
  constructor
  · unfold le
    rw [show sub K (f s) (K.add c (K.neg (K.add (K.mul w (nb K P Ab p w)) r)))
      = K.add (sub K r (sub K (K.add c (K.mul s (ev K p s))) (f s)))
          (K.add (K.mul w (nb K P Ab p w)) (K.mul s (ev K p s))) by lib_ring]
    exact P.nn_add _ _ b2 a2
  · unfold le
    rw [show sub K (K.add c (K.add (K.mul w (nb K P Ab p w)) r)) (f s)
      = K.add (sub K r (sub K (f s) (K.add c (K.mul s (ev K p s)))))
          (K.add (K.mul w (nb K P Ab p w)) (K.neg (K.mul s (ev K p s)))) by lib_ring]
    exact P.nn_add _ _ b1 a1

include htot in
/-- **Positivity test.** If c ≥ w·nb p w + r then f(s) ≥ 0. -/
theorem rep_pos {f : R → R} {c : R} {p : List R} {r w s : R} (hw : P.nn w)
    (hf : Rep K P f (c :: p) r w) (hs : Close K P w s K.zero)
    (hc : le K P (K.add (K.mul w (nb K P Ab p w)) r) c) : P.nn (f s) := by
  have h := (rep_bracket K P htot Ab hw hf hs).1
  apply nn_of_le_zero K P
  apply le_trans K P _ h
  unfold le at hc ⊢
  rw [show sub K (K.add c (K.neg (K.add (K.mul w (nb K P Ab p w)) r))) K.zero
    = sub K c (K.add (K.mul w (nb K P Ab p w)) r) by lib_ring]
  exact hc

end LibTMB

#print axioms LibTMB.rep_bracket
#print axioms LibTMB.rep_pos
