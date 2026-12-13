/-
  ym/ZxAbs — T45C-g5 step 7: positivity of the weighted integral.  For a code-indexed certified Haar structure and
  weights w_i certified ≥ m ≥ 0, the weighted integral Z_X = I(X Π w) of a certified-bounded observable
  (−C ≤ F ≤ C) is bounded by the weighted integral of the constant:
      −Z_C ≤ Z_F ≤ Z_C,     Z_C = I(C Π w).
  This is the bound abs Z(F) ≤ C Z(1) that makes the normalised expectations Z(F)/Z(1) bounded by C uniformly in the
  box (the box-uniform replacement of the bound Z_m of ym/ZNGBound).
    cert_prod   the product of the weights is certified nonnegative
    zx_abs      the two-sided bound above
  Lean 4 core only, no axioms.
-/
import ym.ProdSOSE
import ym.DupAlgHE
import ym.BoundE

namespace ZxAbs

open YMChain PosRatio LinkIntegral Closure HaarE HaarPolyE DupAlgHE

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {G : Type} {L : Nat} (H : HaarE K O G L)

theorem cert_prod (w : Nat → H.A) (m : R) (hm : O.le K.zero m) (hw : ∀ k, H.Cert (H.add (w k) (H.neg (H.const m))))
    (M : List Bool) : H.Cert (prodC K O H w 0 M) :=
  ProdSOSE.cert_prodC K O H w (fun i => ProdSOSE.cert_of_subE K O H (w i) m hm (hw i)) 0 M

/-- **the weighted integral of a bounded observable is bounded by the weighted integral of the bound** -/
theorem zx_abs (w : Nat → H.A) (m : R) (hm : O.le K.zero m) (hw : ∀ k, H.Cert (H.add (w k) (H.neg (H.const m))))
    (M : List Bool) (C : R) (F : H.A) (hF : BoundE.Bd K O H C F) :
    O.le (K.neg (ZxE K O H w M (H.const C))) (ZxE K O H w M F) ∧ O.le (ZxE K O H w M F) (ZxE K O H w M (H.const C)) := by
  have hP := cert_prod K O H w m hm hw M
  have c1 := H.cert_mul _ _ hF.1 hP
  have c2 := H.cert_mul _ _ hF.2 hP
  unfold ZxE
  constructor
  · have u : H.Cert (H.add (H.mul F (prodC K O H w 0 M)) (H.neg (H.neg (H.mul (H.const C) (prodC K O H w 0 M))))) :=
      H.cert_ext _ _ (fun c => by
        ev_norm
        generalize H.ev F c = f; generalize H.ev (prodC K O H w 0 M) c = p
        lib_ring) c2
    have t := I_monoE K O H _ _ u
    rw [I_neg K O H] at t
    exact t
  · have u : H.Cert (H.add (H.mul (H.const C) (prodC K O H w 0 M)) (H.neg (H.mul F (prodC K O H w 0 M)))) :=
      H.cert_ext _ _ (fun c => by
        ev_norm
        generalize H.ev F c = f; generalize H.ev (prodC K O H w 0 M) c = p
        lib_ring) c1
    exact I_monoE K O H _ _ u

end ZxAbs

#print axioms ZxAbs.cert_prod
#print axioms ZxAbs.zx_abs
