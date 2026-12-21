/-
  lib/WeierChange.lean — T46 shared library, cycle 782 (G711): change of variables of Weierstrass form (x, y) = (u²X + r, u³Y + su²X + t).

    a1c … a6c     old coefficients in terms of new coefficients b_i (inverse of Silverman Table 3.1, no division):
                  a₁ = ub₁ − 2s, a₂ = u²b₂ + sa₁ − 3r + s², a₃ = u³b₃ − ra₁ − 2t,
                  a₄ = u⁴b₄ + sa₃ − 2ra₂ + (t + rs)a₁ − 3r² + 2st, a₆ = u⁶b₆ − ra₄ − r²a₂ − r³ + ta₃ + t² + rta₁
    change_on     (X, Y) on E_b ⇒ (u²X + r, u³Y + su²X + t) on E_a   (E_a − RHS = u⁶ (E_b − RHS))
  Lean 4 core only, no axioms.
-/
import lib.WeierChord

namespace LibWeierChange
open DetChain LibRing LibWeierChord

variable {R : Type} (K : CRing R) (u r s t b1 b2 b3 b4 b6 : R)

/-- **Change of variables preserves the form.** -/
theorem change_on (X Y : R) (h : onW K b1 b2 b3 b4 b6 X Y) :
    onW K (K.add (K.mul u b1) (K.neg (K.mul (K.add K.one K.one) s))) (K.add (K.add (K.add (K.mul (K.mul u u) b2) (K.mul s (K.add (K.mul u b1) (K.neg (K.mul (K.add K.one K.one) s))))) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) r))) (K.mul s s)) (K.add (K.add (K.mul (K.mul (K.mul u u) u) b3) (K.neg (K.mul r (K.add (K.mul u b1) (K.neg (K.mul (K.add K.one K.one) s)))))) (K.neg (K.mul (K.add K.one K.one) t))) (K.add (K.add (K.add (K.add (K.add (K.mul (K.mul (K.mul (K.mul u u) u) u) b4) (K.mul s (K.add (K.add (K.mul (K.mul (K.mul u u) u) b3) (K.neg (K.mul r (K.add (K.mul u b1) (K.neg (K.mul (K.add K.one K.one) s)))))) (K.neg (K.mul (K.add K.one K.one) t))))) (K.neg (K.mul (K.mul (K.add K.one K.one) r) (K.add (K.add (K.add (K.mul (K.mul u u) b2) (K.mul s (K.add (K.mul u b1) (K.neg (K.mul (K.add K.one K.one) s))))) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) r))) (K.mul s s))))) (K.mul (K.add t (K.mul r s)) (K.add (K.mul u b1) (K.neg (K.mul (K.add K.one K.one) s))))) (K.neg (K.mul (K.mul (K.add (K.add K.one K.one) K.one) r) r))) (K.mul (K.mul (K.add K.one K.one) s) t)) (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u) b6) (K.neg (K.mul r (K.add (K.add (K.add (K.add (K.add (K.mul (K.mul (K.mul (K.mul u u) u) u) b4) (K.mul s (K.add (K.add (K.mul (K.mul (K.mul u u) u) b3) (K.neg (K.mul r (K.add (K.mul u b1) (K.neg (K.mul (K.add K.one K.one) s)))))) (K.neg (K.mul (K.add K.one K.one) t))))) (K.neg (K.mul (K.mul (K.add K.one K.one) r) (K.add (K.add (K.add (K.mul (K.mul u u) b2) (K.mul s (K.add (K.mul u b1) (K.neg (K.mul (K.add K.one K.one) s))))) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) r))) (K.mul s s))))) (K.mul (K.add t (K.mul r s)) (K.add (K.mul u b1) (K.neg (K.mul (K.add K.one K.one) s))))) (K.neg (K.mul (K.mul (K.add (K.add K.one K.one) K.one) r) r))) (K.mul (K.mul (K.add K.one K.one) s) t))))) (K.neg (K.mul (K.mul r r) (K.add (K.add (K.add (K.mul (K.mul u u) b2) (K.mul s (K.add (K.mul u b1) (K.neg (K.mul (K.add K.one K.one) s))))) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) r))) (K.mul s s))))) (K.neg (K.mul (K.mul r r) r))) (K.mul t (K.add (K.add (K.mul (K.mul (K.mul u u) u) b3) (K.neg (K.mul r (K.add (K.mul u b1) (K.neg (K.mul (K.add K.one K.one) s)))))) (K.neg (K.mul (K.add K.one K.one) t))))) (K.mul t t)) (K.mul (K.mul r t) (K.add (K.mul u b1) (K.neg (K.mul (K.add K.one K.one) s))))) (K.add (K.mul (K.mul u u) X) r) (K.add (K.add (K.mul (K.mul (K.mul u u) u) Y) (K.mul (K.mul s (K.mul u u)) X)) t) := by
  unfold onW at h ⊢
  lib_lc K [h] [(K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u)]

end LibWeierChange

#print axioms LibWeierChange.change_on
