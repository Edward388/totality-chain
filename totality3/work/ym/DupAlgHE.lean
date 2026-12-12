/-
  ym/DupAlgHE — T45C-g1 step 14: ym/DupAlgHC over a code-indexed Haar structure (ym/DupHE): algebra of the
  duplicated system on codes.
    WhC         the doubled weight code w_i(x) w_i(x′)
    Zdup0E      H2.I(Π_i w_i(x) w_i(x′)) = Z₁²
    ZdupWE      H2.I((U_p − U_p′)(U_q − U_q′) Π w w′) = D + D,  D = Z_{pq} Z₁ − Z_p Z_q   (Z_X = H.I(X Π w))

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.DupHE
import ym.DupAlg
import lib.RingTac

namespace DupAlgHE

open YMChain LinkFactor MaskSum Closure Factor Seeds Indep PosRatio Dup DupAlg HaarE HaarPolyE DupHE

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {G : Type} {L : Nat} (H : HaarE K O G L)
  (D : DupHaarE K O H)

section
variable (w : Nat → H.A) (M : List Bool)

/-- Z_X = H.I(X Π w) -/
def ZxE (X : H.A) : R := H.I (H.mul X (prodC K O H w 0 M))

/-- the doubled weight w_i(x) w_i(x′) -/
def WhC : Nat → D.H2.A := fun i => D.H2.mul (D.lf (w i)) (D.ls (w i))

theorem ev_Wh (y : List (G × G)) :
    D.H2.ev (prodC K O D.H2 (WhC K O H D w) 0 M) y =
      K.mul (H.ev (prodC K O H w 0 M) (fstL y)) (H.ev (prodC K O H w 0 M) (sndL y)) := by
  rw [ev_prodC, ev_prodC, ev_prodC, ← prodW_prod K (fun i => H.ev (w i)) y 0 M]
  exact prodW_congr' K _ _ (fun i y' => by
    show D.H2.ev (D.H2.mul (D.lf (w i)) (D.ls (w i))) y' = _
    rw [D.H2.ev_mul, D.ev_lf, D.ev_ls]) y 0 M

theorem Zdup0E :
    D.H2.I (prodC K O D.H2 (WhC K O H D w) 0 M) =
      K.mul (ZxE K O H w M (H.const K.one)) (ZxE K O H w M (H.const K.one)) := by
  have e1 : ∀ X : H.A, (∀ c, H.ev X c = K.one) → ZxE K O H w M X = H.I (prodC K O H w 0 M) := fun X hX =>
    H.I_ext _ _ (fun c => by rw [H.ev_mul, hX, K.one_mul])
  rw [e1 _ (fun c => H.ev_const _ _), D.H2.I_ext _ (D.H2.mul (D.lf (prodC K O H w 0 M)) (D.ls (prodC K O H w 0 M)))
    (fun y => by rw [ev_Wh, D.H2.ev_mul, D.ev_lf, D.ev_ls]), D.factor]

theorem ZdupWE (Up Uq : H.A) :
    let Dd := K.add (K.mul (ZxE K O H w M (H.mul Up Uq)) (ZxE K O H w M (H.const K.one)))
      (K.neg (K.mul (ZxE K O H w M Up) (ZxE K O H w M Uq)))
    D.H2.I (D.H2.mul (D.H2.mul (D.H2.add (D.lf Up) (D.H2.neg (D.ls Up))) (D.H2.add (D.lf Uq) (D.H2.neg (D.ls Uq))))
        (prodC K O D.H2 (WhC K O H D w) 0 M)) = K.add Dd Dd := by
  intro Dd
  have eC : D.H2.I (D.H2.mul (D.H2.mul (D.H2.add (D.lf Up) (D.H2.neg (D.ls Up))) (D.H2.add (D.lf Uq) (D.H2.neg (D.ls Uq))))
      (prodC K O D.H2 (WhC K O H D w) 0 M)) = D.H2.I (D.H2.add (D.H2.add (D.H2.mul (D.lf (H.mul (H.mul Up Uq) (prodC K O H w 0 M))) (D.ls (H.mul (H.const K.one) (prodC K O H w 0 M)))) (D.H2.neg (D.H2.mul (D.lf (H.mul Up (prodC K O H w 0 M))) (D.ls (H.mul Uq (prodC K O H w 0 M)))))) (D.H2.add (D.H2.neg (D.H2.mul (D.lf (H.mul Uq (prodC K O H w 0 M))) (D.ls (H.mul Up (prodC K O H w 0 M))))) (D.H2.mul (D.lf (H.mul (H.const K.one) (prodC K O H w 0 M))) (D.ls (H.mul (H.mul Up Uq) (prodC K O H w 0 M)))))) := by
    refine D.H2.I_ext _ _ (fun y => ?_)
    rw [D.H2.ev_mul, ev_Wh]
    show _ = D.H2.ev (D.H2.add (D.H2.add (D.H2.mul (D.lf (H.mul (H.mul Up Uq) (prodC K O H w 0 M))) (D.ls (H.mul (H.const K.one) (prodC K O H w 0 M)))) (D.H2.neg (D.H2.mul (D.lf (H.mul Up (prodC K O H w 0 M))) (D.ls (H.mul Uq (prodC K O H w 0 M))))))
      (D.H2.add (D.H2.neg (D.H2.mul (D.lf (H.mul Uq (prodC K O H w 0 M))) (D.ls (H.mul Up (prodC K O H w 0 M))))) (D.H2.mul (D.lf (H.mul (H.const K.one) (prodC K O H w 0 M))) (D.ls (H.mul (H.mul Up Uq) (prodC K O H w 0 M)))))) y
    ev_norm
    repeat (first | rw [D.ev_lf] | rw [D.ev_ls])
    ev_norm
    generalize H.ev Up (fstL y) = a; generalize H.ev Up (sndL y) = a'
    generalize H.ev Uq (fstL y) = b; generalize H.ev Uq (sndL y) = b'
    generalize H.ev (prodC K O H w 0 M) (fstL y) = W; generalize H.ev (prodC K O H w 0 M) (sndL y) = W'
    lib_ring
  rw [eC]
  show D.H2.I (D.H2.add (D.H2.add (D.H2.mul (D.lf (H.mul (H.mul Up Uq) (prodC K O H w 0 M))) (D.ls (H.mul (H.const K.one) (prodC K O H w 0 M)))) (D.H2.neg (D.H2.mul (D.lf (H.mul Up (prodC K O H w 0 M))) (D.ls (H.mul Uq (prodC K O H w 0 M))))))
    (D.H2.add (D.H2.neg (D.H2.mul (D.lf (H.mul Uq (prodC K O H w 0 M))) (D.ls (H.mul Up (prodC K O H w 0 M))))) (D.H2.mul (D.lf (H.mul (H.const K.one) (prodC K O H w 0 M))) (D.ls (H.mul (H.mul Up Uq) (prodC K O H w 0 M)))))) = _
  rw [D.H2.I_add, D.H2.I_add, D.H2.I_add, I_neg K O D.H2, I_neg K O D.H2, D.factor, D.factor, D.factor, D.factor]
  show K.add (K.add (K.mul (ZxE K O H w M (H.mul Up Uq)) (ZxE K O H w M (H.const K.one)))
      (K.neg (K.mul (ZxE K O H w M Up) (ZxE K O H w M Uq))))
      (K.add (K.neg (K.mul (ZxE K O H w M Uq) (ZxE K O H w M Up)))
        (K.mul (ZxE K O H w M (H.const K.one)) (ZxE K O H w M (H.mul Up Uq)))) = _
  rw [K.mul_comm (ZxE K O H w M Uq), K.add_comm (K.neg _) (K.mul (ZxE K O H w M (H.const K.one)) _),
    K.mul_comm (ZxE K O H w M (H.const K.one))]

end

end DupAlgHE

#print axioms DupAlgHE.ev_Wh
#print axioms DupAlgHE.Zdup0E
#print axioms DupAlgHE.ZdupWE
