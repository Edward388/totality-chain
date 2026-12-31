/-
  lang/LegendreLanden — LGL Shimura step E10 (the Landen transformation: the 2-isogeny on the Legendre family). For
  λ = μ^2 the Legendre curve y^2 = x (x − 1)(x − λ) is y^2 = x (x^2 + a x + b) with a = −(1 + μ^2), b = μ^2, and
  its 2-isogenous curve (lang/Isog2Map) has
      a' = −2a = 2 (1 + μ^2),   b' = a^2 − 4b = (1 − μ^2)^2                                         (landen_a, landen_b)
      X^2 + a' X + b' = (X + (1 + μ)^2)(X + (1 − μ)^2)                                             (landen_fac)
  so E' again has full level 2 structure; with c = (1 + μ)^2, c w = 1 and X = c t − c,
      X (X + c)(X + (1 − μ)^2) = c^3 (t − 1) t (t − λ'),   λ' = 4 μ w = 4μ/(1 + μ)^2               (landen_leg)
  i.e. E' is the Legendre curve of parameter λ' = 4√λ/(1 + √λ)^2 (Landen / Gauss AGM step), up to the scaling by c.
    landen_a, landen_b, landen_fac, leg_atoms, landen_leg
  Lean 4 core plus lib/RingTac; proofs by hand (lib_ring), no axioms.
-/
import DetChain
import lib.RingTac

namespace LegendreLanden

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **a' = 2(1 + μ^2).** -/
theorem landen_a (m : R) : K.neg (K.mul (K.add K.one K.one) (K.neg (K.add K.one (K.mul m m)))) = K.mul (K.add K.one K.one) (K.add K.one (K.mul m m)) := by
  lib_ring

/-- **b' = (1 − μ^2)^2.** -/
theorem landen_b (m : R) :
    K.add (K.mul (K.neg (K.add K.one (K.mul m m))) (K.neg (K.add K.one (K.mul m m)))) (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul m m))) = K.mul (K.add K.one (K.neg (K.mul m m))) (K.add K.one (K.neg (K.mul m m))) := by
  lib_ring

/-- **X^2 + a'X + b' = (X + (1 + μ)^2)(X + (1 − μ)^2).** -/
theorem landen_fac (m X : R) :
    K.add (K.add (K.mul X X) (K.mul (K.mul (K.add K.one K.one) (K.add K.one (K.mul m m))) X)) (K.mul (K.add K.one (K.neg (K.mul m m))) (K.add K.one (K.neg (K.mul m m))))
    = K.mul (K.add X (K.mul (K.add K.one m) (K.add K.one m))) (K.add X (K.mul (K.add K.one (K.neg m)) (K.add K.one (K.neg m)))) := by
  lib_ring

/-- the same identity with c, d as atoms (d = c − 4μ). -/
theorem leg_atoms (c d m t w : R) (hd : d = K.add c (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) m))) (hw : K.mul c w = K.one) :
    K.mul (K.add (K.mul c t) (K.neg c)) (K.mul (K.add (K.add (K.mul c t) (K.neg c)) c) (K.add (K.add (K.mul c t) (K.neg c)) d))
    = K.mul (K.mul c (K.mul c c)) (K.mul (K.add t (K.neg K.one)) (K.mul t (K.add t (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul m w)))))) := by
  rw [hd]
  have e : K.mul (K.mul c (K.mul c c)) (K.mul (K.add t (K.neg K.one)) (K.mul t (K.add t (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul m w))))))
      = K.mul (K.mul c c) (K.mul (K.add t (K.neg K.one)) (K.mul t (K.add (K.mul c t) (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul m (K.mul c w))))))) := by
    lib_ring
  rw [e, hw]
  lib_ring

/-- **E' is the Legendre curve of parameter 4μ/(1 + μ)^2.** -/
theorem landen_leg (m t w : R) (hw : K.mul (K.mul (K.add K.one m) (K.add K.one m)) w = K.one) :
    K.mul (K.add (K.mul (K.mul (K.add K.one m) (K.add K.one m)) t) (K.neg (K.mul (K.add K.one m) (K.add K.one m)))) (K.mul (K.add (K.add (K.mul (K.mul (K.add K.one m) (K.add K.one m)) t) (K.neg (K.mul (K.add K.one m) (K.add K.one m)))) (K.mul (K.add K.one m) (K.add K.one m))) (K.add (K.add (K.mul (K.mul (K.add K.one m) (K.add K.one m)) t) (K.neg (K.mul (K.add K.one m) (K.add K.one m)))) (K.mul (K.add K.one (K.neg m)) (K.add K.one (K.neg m)))))
    = K.mul (K.mul (K.mul (K.add K.one m) (K.add K.one m)) (K.mul (K.mul (K.add K.one m) (K.add K.one m)) (K.mul (K.add K.one m) (K.add K.one m)))) (K.mul (K.add t (K.neg K.one)) (K.mul t (K.add t (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul m w)))))) :=
  leg_atoms K (K.mul (K.add K.one m) (K.add K.one m)) (K.mul (K.add K.one (K.neg m)) (K.add K.one (K.neg m))) m t w (by lib_ring) hw

end

end LegendreLanden

#print axioms LegendreLanden.landen_a
#print axioms LegendreLanden.landen_b
#print axioms LegendreLanden.landen_fac
#print axioms LegendreLanden.leg_atoms
#print axioms LegendreLanden.landen_leg
