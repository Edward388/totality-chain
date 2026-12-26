/-
  ns/Next2D.lean — T37 goal G795cnB2-c5 (v) (the next data stays two-dimensional): if a and s are two-dimensional
  (ns/Plane2DS.TwoD with stream coefficients psi_a, psi_s) then so is the Crank-Nicolson update
  aNext a s = 2 s - a (ns/CNZero), with stream coefficients 2 psi_s - psi_a: k-perp is linear in psi.
    sperp_comb   2 (k-perp b) - (k-perp a) = k-perp (2 b - a)
    next_twoD    the statement
  Lean 4 core plus ns/Plane2DS, ns/CNZero. Proofs by hand.
-/
import ns.Plane2DS
import ns.CNZero

namespace Next2D
open LibRat LibRing GalerkinQ CNZero Plane2DS Triad2D

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **2 (k-perp b) - (k-perp a) = k-perp (2 b - a).** -/
theorem sperp_comb (q : K3) (b a : Cx) :
    vadd (vsc (qI 2) (sperp q b)) (vneg (sperp q a)) = sperp q (cadd (csc (qI 2) b) (csc (negQ oneQ) a)) := by
  generalize qI 2 = t
  exact v_ext _ _
    (show A (M t (M (N (qI q.2.1)) b.re)) (M (N ratR.one) (M (N (qI q.2.1)) a.re))
        = M (N (qI q.2.1)) (A (M t b.re) (M (N ratR.one) a.re)) by lib_ring)
    (show A (M t (M (N (qI q.2.1)) b.im)) (M (N ratR.one) (M (N (qI q.2.1)) a.im))
        = M (N (qI q.2.1)) (A (M t b.im) (M (N ratR.one) a.im)) by lib_ring)
    (show A (M t (M (qI q.1) b.re)) (M (N ratR.one) (M (qI q.1) a.re))
        = M (qI q.1) (A (M t b.re) (M (N ratR.one) a.re)) by lib_ring)
    (show A (M t (M (qI q.1) b.im)) (M (N ratR.one) (M (qI q.1) a.im))
        = M (qI q.1) (A (M t b.im) (M (N ratR.one) a.im)) by lib_ring)
    (show A (M t ratR.zero) (M (N ratR.one) ratR.zero) = ratR.zero by lib_ring)
    (show A (M t ratR.zero) (M (N ratR.one) ratR.zero) = ratR.zero by lib_ring)

/-- **The update 2 s - a of two-dimensional a, s is two-dimensional.** -/
theorem next_twoD (a s : K3 → V) (ψa ψs : K3 → Cx) (ha : TwoD a ψa) (hs : TwoD s ψs) :
    TwoD (aNext a s) (fun q => cadd (csc (qI 2) (ψs q)) (csc (negQ oneQ) (ψa q))) := fun q =>
  ⟨by
    show vadd (vsc (qI 2) (s q)) (vneg (a q)) = _
    rw [(hs q).1, (ha q).1]
    exact sperp_comb q (ψs q) (ψa q),
   fun hq => by
    show cadd (csc (qI 2) (ψs q)) (csc (negQ oneQ) (ψa q)) = cz
    rw [(hs q).2 hq, (ha q).2 hq]
    generalize qI 2 = t
    exact ProjDiv.cx_ext
      (show A (M t ratR.zero) (M (N ratR.one) ratR.zero) = ratR.zero by lib_ring)
      (show A (M t ratR.zero) (M (N ratR.one) ratR.zero) = ratR.zero by lib_ring)⟩

end Next2D

#print axioms Next2D.sperp_comb
#print axioms Next2D.next_twoD
