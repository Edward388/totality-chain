/-
  ym/ReynSpan — T45C-CL1-G-e step (e3, span): the conjugation average of a polynomial is the combination of the
  averages of its monomials,
      R f (c) = Σ_{(a, m) ∈ f} a · R(m)(c)        (values at every configuration c).
  With Reyn.reyn_class (a class function is its own average) every class polynomial is a combination of the
  candidates R(m), m running over the monomials of the first matrix; with ConjInv.conj_inv each R(m) is a class
  function.  So the Gram–Schmidt run over the R(m) of degree ≤ d (ym/GSRun) spans the class polynomials of
  degree ≤ d.
    rsum        Σ a · R(m)(c)
    reyn_mono   R(a m) = a · R(m)
    reyn_span   R f = rsum f
  Lean 4 core only, no axioms.
-/
import ym.Reyn

namespace ReynSpan

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.PartH HaarGenP HaarGenI HaarGenJ

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

/-- Σ a · R(m)(c) over the terms of f -/
def rsum (x : List (Nat → Q)) : MP → Q
  | [] => zeroQ
  | (a, m) :: r => addQ (mulQ a (evC G.N (Reyn.reyn G h [(oneQ, m)]) x)) (rsum x r)

include hh in
/-- the average of a scaled monomial -/
theorem reyn_mono (a : Q) (m : List Nat) (x : List (Nat → Q)) :
    evC G.N (Reyn.reyn G h [(a, m)]) x = mulQ a (evC G.N (Reyn.reyn G h [(oneQ, m)]) x) := by
  rw [Reyn.ev_reyn G h hh, Reyn.ev_reyn G h hh, ← hh.smul]
  refine hh.congr _ _ (specH_only _ _ _) (only_scale G a _ (specH_only _ _ _)) (fun σ => ?_)
  rw [ev_specH, evP_scale, ev_specH]
  change evP _ (subst _ [(a, m)]) = mulQ (mulQ a (evMono σ [])) (evP _ (subst _ [(oneQ, m)]))
  rw [evP_subst, evP_subst]
  show ratR.add (ratR.mul a _) ratR.zero = ratR.mul (ratR.mul a ratR.one) (ratR.add (ratR.mul ratR.one _) ratR.zero)
  lib_ring

include hh in
/-- **the average is the combination of the averages of the monomials** -/
theorem reyn_span (x : List (Nat → Q)) : ∀ f : MP, evC G.N (Reyn.reyn G h f) x = rsum G h x f
  | [] => rfl
  | (a, m) :: r => by
    have e1 : Reyn.reyn G h ((a, m) :: r) = mpAdd (Reyn.reyn G h [(a, m)]) (Reyn.reyn G h r) :=
      Reyn.reyn_add G h [(a, m)] r
    rw [e1, HaarGenE.evC_add G, reyn_mono G h hh, reyn_span x r]
    rfl

end

end ReynSpan

#print axioms ReynSpan.reyn_mono
#print axioms ReynSpan.reyn_span
