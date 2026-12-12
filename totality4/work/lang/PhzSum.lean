/-
  lang/PhzSum — T49 (O3') assembly: **φ_z(v) = Σ_b castZ(v(b))·z^b** over CMInert.allZ (the RootsConst form).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.CycEis

namespace PhzSum

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing LibRing

theorem phz_sum {S : Type} (E : CRing S) (m : Nat) (z : S) (v : V Int (m + 1)) :
    CycEis.phz E m z v
      = sumK E (fun b => E.mul (castZ E (gt LibInt.intR m v b)) (Frobenius.pw E z b.val)) (CMInert.allZ m (m + 1)) := by
  show sumK E (fun b => E.mul (gt E m (GEval.gmap LibInt.intR m (castZ E) v) b) (Frobenius.pw E z b.val)) (L m) = _
  exact sumK_ext E _ _ (fun b => by
    show E.mul (gt E m (tb m (fun a => castZ E (gt LibInt.intR m v a))) b) (Frobenius.pw E z b.val) = _
    rw [gt_tb]) (L m)

end PhzSum

#print axioms PhzSum.phz_sum
