/-
  ym/DupAlgHC — T45C-g1 step 7: ym/DupAlgH over a certified Haar structure (ym/DupHC): algebra of the duplicated
  system, same proofs.
    Zdup0_H     H2.I(Π_i w_i(x) w_i(x′)) = Z₀²
    ZdupW_H     H2.I((U_p − U_p′)(U_q − U_q′) Π w w′) = D + D,  D = Z_{pq} Z₁ − Z_p Z_q   (Z_X = H.I(X Π w))

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.DupHC
import ym.DupAlg

namespace DupAlgHC

open YMChain LinkFactor MaskSum Closure Factor Seeds Indep PosRatio Dup DupAlg HaarSOS HaarPolyC DupHC

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {G : Type} {L : Nat} (H : HaarC K O G L) (D : DupHaar K O H)

section
variable (w : Nat → List G → R) (M : List Bool)

def ZxH (X : List G → R) : R := H.I (fun x => K.mul (X x) (prodW K w 0 M x))

theorem Zdup0_H (hwa : ∀ i, H.adm (w i)) :
    D.H2.I (fun y => prodW K (What K w) 0 M y) = K.mul (ZxH K O H w M (fun _ => K.one)) (ZxH K O H w M (fun _ => K.one)) := by
  have pw := adm_prodW K O H w hwa 0 M
  show D.H2.I (fun y => prodW K (fun i y => K.mul (w i (fstL y)) (w i (sndL y))) 0 M y) = _
  rw [D.H2.I_ext _ _ (fun y => prodW_prod K w y 0 M), D.factor _ _ pw pw]
  unfold ZxH
  rw [H.I_ext (fun x => K.mul K.one (prodW K w 0 M x)) _ (fun x => K.one_mul _)]

theorem ZdupW_H (hwa : ∀ i, H.adm (w i)) (Up Uq : List G → R) (hUp : H.adm Up) (hUq : H.adm Uq) :
    let Dd := K.add (K.mul (ZxH K O H w M (fun x => K.mul (Up x) (Uq x))) (ZxH K O H w M (fun _ => K.one)))
      (K.neg (K.mul (ZxH K O H w M Up) (ZxH K O H w M Uq)))
    D.H2.I (fun y => K.mul (K.mul (K.add (Up (fstL y)) (K.neg (Up (sndL y)))) (K.add (Uq (fstL y)) (K.neg (Uq (sndL y)))))
        (prodW K (What K w) 0 M y)) = K.add Dd Dd := by
  intro Dd
  have nm := Signed.neg_mul' K
  have nn := Signed.neg_neg' K
  have mul4 : ∀ a b c d : R, K.mul (K.mul a b) (K.mul c d) = K.mul (K.mul a c) (K.mul b d) := fun a b c d => by
    rw [K.mul_assoc, ← K.mul_assoc b c d, K.mul_comm b c, K.mul_assoc c b d, ← K.mul_assoc]
  have pt : ∀ y : List (G × G),
      K.mul (K.mul (K.add (Up (fstL y)) (K.neg (Up (sndL y)))) (K.add (Uq (fstL y)) (K.neg (Uq (sndL y)))))
        (prodW K (What K w) 0 M y)
      = K.add (K.add (K.mul (K.mul (K.mul (Up (fstL y)) (Uq (fstL y))) (prodW K w 0 M (fstL y))) (K.mul K.one (prodW K w 0 M (sndL y))))
                (K.neg (K.mul (K.mul (Up (fstL y)) (prodW K w 0 M (fstL y))) (K.mul (Uq (sndL y)) (prodW K w 0 M (sndL y))))))
          (K.add (K.neg (K.mul (K.mul (Uq (fstL y)) (prodW K w 0 M (fstL y))) (K.mul (Up (sndL y)) (prodW K w 0 M (sndL y)))))
                (K.mul (K.mul K.one (prodW K w 0 M (fstL y))) (K.mul (K.mul (Up (sndL y)) (Uq (sndL y))) (prodW K w 0 M (sndL y))))) := by
    intro y
    show K.mul _ (prodW K (fun i y => K.mul (w i (fstL y)) (w i (sndL y))) 0 M y) = _
    rw [prodW_prod K w y 0 M]
    generalize Up (fstL y) = a
    generalize Up (sndL y) = a'
    generalize Uq (fstL y) = b
    generalize Uq (sndL y) = b'
    generalize prodW K w 0 M (fstL y) = W
    generalize prodW K w 0 M (sndL y) = W'
    rw [DetChain.right_distrib, K.distrib, K.distrib, DetChain.right_distrib, DetChain.right_distrib, DetChain.right_distrib]
    congr 1
    · congr 1
      · rw [K.one_mul, ← K.mul_assoc]
      · rw [K.mul_comm a (K.neg b'), nm b' a, nm (K.mul b' a) (K.mul W W'), K.mul_comm b' a, mul4]
    · congr 1
      · rw [nm a' b, nm (K.mul a' b) (K.mul W W'), K.mul_comm a' b, mul4]
      · rw [nm a' (K.neg b'), K.mul_comm a' (K.neg b'), nm b' a', nn, K.one_mul, K.mul_comm b' a',
          K.mul_comm (K.mul a' b') (K.mul W W'), K.mul_assoc, K.mul_comm W' (K.mul a' b')]
  have pw := adm_prodW K O H w hwa 0 M
  have a1 : H.adm (fun x => K.mul (K.mul (Up x) (Uq x)) (prodW K w 0 M x)) := H.adm_mul _ _ (H.adm_mul _ _ hUp hUq) pw
  have a0 : H.adm (fun x => K.mul K.one (prodW K w 0 M x)) := H.adm_mul _ _ (H.adm_const _) pw
  have ap : H.adm (fun x => K.mul (Up x) (prodW K w 0 M x)) := H.adm_mul _ _ hUp pw
  have aq : H.adm (fun x => K.mul (Uq x) (prodW K w 0 M x)) := H.adm_mul _ _ hUq pw
  have L2 : ∀ φ ψ : List G → R, H.adm φ → H.adm ψ → D.H2.adm (fun y => K.mul (φ (fstL y)) (ψ (sndL y))) :=
    fun φ ψ hφ hψ => D.H2.adm_mul _ _ (D.lift_fst φ hφ) (D.lift_snd ψ hψ)
  rw [D.H2.I_ext _ _ pt]
  rw [D.H2.I_add _ _ (D.H2.adm_add _ _ (L2 _ _ a1 a0) (D.H2.adm_neg _ (L2 _ _ ap aq)))
      (D.H2.adm_add _ _ (D.H2.adm_neg _ (L2 _ _ aq ap)) (L2 _ _ a0 a1)),
    D.H2.I_add _ _ (L2 _ _ a1 a0) (D.H2.adm_neg _ (L2 _ _ ap aq)),
    D.H2.I_add _ _ (D.H2.adm_neg _ (L2 _ _ aq ap)) (L2 _ _ a0 a1),
    I_neg K O D.H2 _ (L2 _ _ ap aq), I_neg K O D.H2 _ (L2 _ _ aq ap),
    D.factor _ _ a1 a0, D.factor _ _ ap aq, D.factor _ _ aq ap, D.factor _ _ a0 a1]
  show K.add (K.add (K.mul (ZxH K O H w M _) (ZxH K O H w M _)) (K.neg (K.mul (ZxH K O H w M Up) (ZxH K O H w M Uq))))
      (K.add (K.neg (K.mul (ZxH K O H w M Uq) (ZxH K O H w M Up))) (K.mul (ZxH K O H w M (fun _ => K.one)) (ZxH K O H w M _))) = _
  rw [K.mul_comm (ZxH K O H w M Uq), K.add_comm (K.neg _) (K.mul (ZxH K O H w M (fun _ => K.one)) _),
    K.mul_comm (ZxH K O H w M (fun _ => K.one))]

end

end DupAlgHC

#print axioms DupAlgHC.Zdup0_H
#print axioms DupAlgHC.ZdupW_H
