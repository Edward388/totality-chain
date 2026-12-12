/-
  ns/TruncBoundP.lean — T37 (goal G859c2-s3z-3): ns/TruncBound.err_bound for the projected truncation error: for a
  per-mode projection Pm r with |Pm r x|² ≤ |x|² (the Leray projection on each Fourier mode),
    err_bound_P   Σ_r |Pm r (N_l(a,a)_r − N_{l∩N}(a,a)_r)|² ≤ the bound of err_bound.
  Lean 4 core plus ns/TruncBound.
-/
import ns.TruncBound

namespace TruncBoundP
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceBilin EnstDiff ForceDiff TruncError
  WeightSplit LatticeSum TruncBound

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **The projected truncation error obeys the unprojected error bound.** -/
theorem err_bound_P (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc R' t0 : Nat) (hRM : R' ≤ M)
    (ι : R) (a : I → V3 R)
    (Pm : I → V3 R → V3 R) (hne : ∀ r x, Le K O.toCone (dot3 K (Pm r x) (Pm r x)) (dot3 K x x)) :
    Le K O.toCone
      (lsum K (fun r => dot3 K (Pm r (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) a a r)
          (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) a a r)))
        (Pm r (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) a a r)
          (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) a a r)))) l)
      (K.add
        (K.mul (K.add K.one K.one) (K.add
          (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (lsum K (fun p => K.mul (wt K kz p) (dot3 K (hiF K (lowB Rc kz) a p) (hiF K (lowB Rc kz) a p))) l)
            (K.mul (K.add (K.mul (castN K (cube R')) K.one) (K.mul (castN K 135) (iv K inv (R' + 1))))
              (lsum K (fun q => K.mul (wt K kz q) (dot3 K (a q) (a q))) l)))))
          (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (hiF K (lowB Rc kz) a p) (hiF K (lowB Rc kz) a p))) l)
            (K.mul (K.add (K.mul (castN K (cube R')) (K.mul (inv (castN K (t0 + 1))) (inv (castN K (t0 + 1)))))
                (K.mul (castN K 135) (iv K inv (R' + 1))))
              (lsum K (fun q => K.mul (wt K kz q) (dot3 K (a q) (a q))) l)))))))
        (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (a p) (a p))) l)
          (K.mul (castN K 135) (lsum K (fun q => K.mul (wt K kz q) (dot3 K (hiF K (lowB Rc kz) a q) (hiF K (lowB Rc kz) a q))) l)))))) :=
  le_trans' K O.toCone _ _ _
    (ForceBound.lsum_le K O.toCone _ _ (fun r => hne r _) l)
    (err_bound K O inv mul_inv h10 l kz hd h1 M hM Rc R' t0 hRM ι a)

end Gen

end TruncBoundP

#print axioms TruncBoundP.err_bound_P
