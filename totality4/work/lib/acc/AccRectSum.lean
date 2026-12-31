/-
  lib/acc/AccRectSum.lean — T46 shared library, P vs NP cell 5' (round 1578, route F1 step 6e). Sums of rectangles,
  over any commutative ring with a positive cone. corr ph ps is the correlation sum over {0,1}^n of the rectangle
  ph(u) ps(v) with (-1)^IP. For a list rs of m rectangles with values in [-1,1],
    (sum over rs of corr)^2 <= m * (m * 2^(3n))                                              (rect_sum)
  so any function that is a sum of m such rectangles (for example a c-bit two-party protocol, m <= 2^c leaves) has
  squared correlation at most m^2 2^(3n) with (-1)^IP. Uses one_remove (AccDiscCS) with weight 1 and lindsey_rect; allU states the [-1,1] condition for each rectangle of
  the list, and sq_le_list sums the rectangle bounds.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLindseyRect
namespace LibAccRectSum
set_option autoImplicit false
open DetChain LibRing LibCS LibAccDiscStep LibAccDiscCS
open LibAccGipBias (sgn allV tk)
open LibAccIpOrth (ipL)
open LibAccDiscIter (le_trans' mul_le)
open LibAccLindseyRect (tk_nn lindsey_rect)

variable {R : Type} (K : CRing R)

def corr (n : Nat) (ph ps : List Bool → R) : R :=
  sL K (fun u => K.mul (ph u) (sL K (fun v => K.mul (ps v) (sgn K (ipL u v))) (allV n))) (allV n)

/-- the cone condition x^2 <= 1. -/
def unitB (P : Pos K) (f : List Bool → R) : Prop := ∀ u, P.nn (sub K K.one (K.mul (f u) (f u)))

/-- every rectangle of the list has values in [-1,1]. -/
def allU (P : Pos K) : List ((List Bool → R) × (List Bool → R)) → Prop
  | [] => True
  | r :: rs => (unitB K P r.1 ∧ unitB K P r.2) ∧ allU P rs

theorem sq_le_list (P : Pos K) (n : Nat) : ∀ rs : List ((List Bool → R) × (List Bool → R)), allU K P rs →
    P.nn (sub K (K.mul (cnt K rs) (K.mul (tk K n) (K.mul (tk K n) (tk K n))))
      (sL K (fun r => K.mul (corr K n r.1 r.2) (corr K n r.1 r.2)) rs))
  | [], _ => by
    have e : sub K (K.mul (cnt K ([] : List ((List Bool → R) × (List Bool → R)))) (K.mul (tk K n) (K.mul (tk K n) (tk K n))))
        (sL K (fun r : (List Bool → R) × (List Bool → R) => K.mul (corr K n r.1 r.2) (corr K n r.1 r.2)) []) = K.zero := by
      show sub K (K.mul K.zero _) K.zero = K.zero; lib_ring
    rw [e]; exact P.nn_zero
  | r :: rs, h => by
    have h1 : P.nn (sub K (K.mul (tk K n) (K.mul (tk K n) (tk K n))) (K.mul (corr K n r.1 r.2) (corr K n r.1 r.2))) :=
      lindsey_rect K P n r.1 r.2 h.1.1 h.1.2
    have h2 := sq_le_list P n rs h.2
    have e : sub K (K.mul (cnt K (r :: rs)) (K.mul (tk K n) (K.mul (tk K n) (tk K n))))
        (sL K (fun r => K.mul (corr K n r.1 r.2) (corr K n r.1 r.2)) (r :: rs))
        = K.add (sub K (K.mul (tk K n) (K.mul (tk K n) (tk K n))) (K.mul (corr K n r.1 r.2) (corr K n r.1 r.2)))
            (sub K (K.mul (cnt K rs) (K.mul (tk K n) (K.mul (tk K n) (tk K n))))
              (sL K (fun r => K.mul (corr K n r.1 r.2) (corr K n r.1 r.2)) rs)) := by
      show sub K (K.mul (K.add K.one (cnt K rs)) _) (K.add (K.mul (corr K n r.1 r.2) (corr K n r.1 r.2)) _) = _
      lib_ring
    rw [e]; exact P.nn_add _ _ h1 h2

theorem cnt_nn {X : Type} (P : Pos K) : ∀ l : List X, P.nn (cnt K l)
  | [] => P.nn_zero
  | _ :: l => by
    have e : K.one = K.mul K.one K.one := by lib_ring
    show P.nn (K.add K.one (cnt K l))
    exact P.nn_add _ _ (by rw [e]; exact P.nn_sq _) (cnt_nn P l)

/-- **rect_sum**: m rectangles with values in [-1,1] have squared total correlation at most m^2 2^(3n). -/
theorem rect_sum (P : Pos K) (n : Nat) (rs : List ((List Bool → R) × (List Bool → R)))
    (hr : allU K P rs) :
    P.nn (sub K (K.mul (cnt K rs) (K.mul (cnt K rs) (K.mul (tk K n) (K.mul (tk K n) (tk K n)))))
      (K.mul (sL K (fun r => corr K n r.1 r.2) rs) (sL K (fun r => corr K n r.1 r.2) rs))) := by
  have h1 := one_remove K P (fun _ => K.one) (fun r => corr K n r.1 r.2) (fun _ => by
    have e : sub K K.one (K.mul K.one K.one) = K.zero := by lib_ring
    rw [e]; exact P.nn_zero) rs
  rw [LibAccDiscStep.sB_pr, LibAccDiscStep.sC_pr] at h1
  have e1 : sL K (fun r => K.mul K.one (corr K n r.1 r.2)) rs = sL K (fun r => corr K n r.1 r.2) rs :=
    sL_congr K _ _ (fun r => by show K.mul K.one _ = _; lib_ring) rs
  rw [e1] at h1
  have hs := sq_le_list K P n rs hr
  have h2 := mul_le K P (cnt K rs) _ _ (cnt_nn K P rs) hs
  exact le_trans' K P _ _ _ h1 h2

end LibAccRectSum

#print axioms LibAccRectSum.sq_le_list
#print axioms LibAccRectSum.cnt_nn
#print axioms LibAccRectSum.rect_sum
