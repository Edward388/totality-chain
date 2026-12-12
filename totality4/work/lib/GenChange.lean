/-
  lib/GenChange.lean — T46 shared library (G1999): the homogeneous change of variables q·x_i = a_i + t_i applied to a
  constraint polynomial (the companion of LibBoxN.box_change, which transports the conclusion).

    gen_change_eq   G_h(es(t)) = q^d·G(x)          when es(t) = q·ds(x) coordinatewise and G = G_h ∘ ds
    gen_change      g(x) ≥ 0, q ≥ 0 ⇒ G_h(es(t)) ≥ 0
  Used by work/gen_cert.py rayg --q (rational lower bounds with constraints).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.BoxN

namespace LibGenChange
open DetChain LibRing YMChain LibPolyN LibPolyNFast LibDegBound LibHomogChange LibPsatzN

section
variable {R : Type} (K : CRing R)

theorem gen_change_eq (G Gh : PEN) (d : Nat) (hh : homogF d Gh = true) (ds es : List PEN)
    (hdeh : identF G (substN ds Gh) = true) (q : R) (xs ts : List R)
    (hrel : RelEnv K q (evs K xs ds) (evs K ts es)) :
    evalEN K ts (substN es Gh) = K.mul (pw K q d) (evalEN K xs G) := by
  rw [eval_substN, homog_ratio K Gh d hh q _ _ hrel, ← eval_substN, ← identF_sound K _ _ hdeh xs]

variable (O : ORing K)

theorem gen_change (G Gh : PEN) (d : Nat) (hh : homogF d Gh = true) (ds es : List PEN)
    (hdeh : identF G (substN ds Gh) = true) (q : R) (hq : O.le K.zero q) (xs ts : List R)
    (hrel : RelEnv K q (evs K xs ds) (evs K ts es)) (hg : O.le K.zero (evalEN K xs G)) :
    O.le K.zero (evalEN K ts (substN es Gh)) := by
  rw [gen_change_eq K G Gh d hh ds es hdeh q xs ts hrel]
  exact O.mul_nonneg _ _ (LibChebPow.pw_nonneg K O q hq d) hg

end

end LibGenChange

#print axioms LibGenChange.gen_change_eq
#print axioms LibGenChange.gen_change
