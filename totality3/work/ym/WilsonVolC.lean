/-
  ym/WilsonVolC — T45C-g1 step 5: ym/WilsonVol over a certified Haar structure (ym/HaarSOS), so that the positivity
  inputs of the volume step hold for the Haar integral of every gauge group of T45C.  Weights w with w − m certified
  (m ≥ 0) replace the pointwise bounds m ≤ w:
    Z_geC    m^{#M} ≤ Z_M = ⟨1⟩ unnormalised
    Z_posC   Z_M ≥ 0 and Z_M ≠ 0 (m ≠ 0)
    Ew_geC   m ≤ ⟨w_y⟩_M = Z_M(w_y)/Z_M
  Lean 4 core only, no axioms.
-/
import ym.WilsonVol
import ym.HaarPolyC
import ym.ProdSOS
import lib.RingTac

namespace WilsonVolC

open YMChain LinkIntegral Seeds PosRatio OField Signed Closure HaarSOS ProdSOS HaarPolyC

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OF K O) {G : Type} {L : Nat} (H : HaarC K O G L)

/-- the unnormalised expectation of X in the volume M: I (X · Π_M w) -/
def ZxC (w : Nat → List G → R) (M : List Bool) (X : List G → R) : R := H.I (fun x => K.mul (X x) (prodW K w 0 M x))

theorem Z_geC (w : Nat → List G → R) (hwa : ∀ i, H.adm (w i)) (m : R) (hm : O.le K.zero m)
    (hw : ∀ k, H.Cert (fun c => K.add (w k c) (K.neg m))) (M : List Bool) :
    O.le (pwR K m (cnt M)) (ZxC K O H w M (fun _ => K.one)) := by
  have hc := H.cert_ext _ (fun c => K.add (K.mul K.one (prodW K w 0 M c)) (K.neg (pwR K m (cnt M))))
    (fun c => by
      show K.add (prodW K w 0 M c) (K.neg (pwR K m (cnt M))) =
        K.add (K.mul K.one (prodW K w 0 M c)) (K.neg (pwR K m (cnt M)))
      rw [K.one_mul])
    (cert_prodW_ge K O H w m hm hw 0 M)
  have := I_monoC K O H (fun _ => pwR K m (cnt M)) (fun x => K.mul K.one (prodW K w 0 M x)) (H.adm_const _)
    (H.adm_mul _ _ (H.adm_const _) (adm_prodW K O H w hwa 0 M)) hc
  rw [I_const K O H] at this; exact this

theorem Z_posC (w : Nat → List G → R) (hwa : ∀ i, H.adm (w i)) (m : R) (hm : O.le K.zero m) (hmne : m ≠ K.zero)
    (hw : ∀ k, H.Cert (fun c => K.add (w k c) (K.neg m))) (M : List Bool) :
    O.le K.zero (ZxC K O H w M (fun _ => K.one)) ∧ ZxC K O H w M (fun _ => K.one) ≠ K.zero := by
  have h1 := zero_le_one K O
  have g := Z_geC K O H w hwa m hm hw M
  have pm : O.le K.zero (pwR K m (cnt M)) := AreaLower.pw_nn K O m hm h1 _
  have pne : pwR K m (cnt M) ≠ K.zero := SpecGap.pw_ne K O h1 m hm hmne (cnt M)
  refine ⟨O.le_trans _ _ _ pm g, fun e => pne (O.le_antisymm _ _ (by rw [e] at g; exact g) pm)⟩

theorem Ew_geC (w : Nat → List G → R) (hwa : ∀ i, H.adm (w i)) (m : R) (hm : O.le K.zero m) (hmne : m ≠ K.zero)
    (hw : ∀ k, H.Cert (fun c => K.add (w k c) (K.neg m))) (M : List Bool) (y : Nat) :
    O.le m (E K O F (ZxC K O H w M (w y)) (ZxC K O H w M (fun _ => K.one))) := by
  have zp := Z_posC K O H w hwa m hm hmne hw M
  have hP := cert_prodW K O H w (fun i => cert_of_sub K O H (w i) m hm (hw i)) 0 M
  have hc := H.cert_ext _ (fun c => K.add (K.mul (w y c) (prodW K w 0 M c))
      (K.neg (K.mul m (K.mul K.one (prodW K w 0 M c)))))
    (fun c => by
      show K.mul (K.add (w y c) (K.neg m)) (prodW K w 0 M c) =
        K.add (K.mul (w y c) (prodW K w 0 M c)) (K.neg (K.mul m (K.mul K.one (prodW K w 0 M c))))
      generalize prodW K w 0 M c = P; generalize w y c = x
      lib_ring)
    (H.cert_mul _ _ (hw y) hP)
  have a := I_monoC K O H (fun x => K.mul m (K.mul K.one (prodW K w 0 M x))) (fun x => K.mul (w y x) (prodW K w 0 M x))
    (H.adm_mul _ _ (H.adm_const _) (H.adm_mul _ _ (H.adm_const _) (adm_prodW K O H w hwa 0 M)))
    (H.adm_mul _ _ (hwa y) (adm_prodW K O H w hwa 0 M)) hc
  rw [H.I_smul _ _ (H.adm_mul _ _ (H.adm_const _) (adm_prodW K O H w hwa 0 M))] at a
  have b := O.mul_le_mul_right _ _ _ a (F.inv_pos _ zp.1 zp.2)
  have zdef : H.I (fun c => K.mul K.one (prodW K w 0 M c)) = ZxC K O H w M (fun _ => K.one) := rfl
  rw [zdef, K.mul_assoc, F.mul_inv _ zp.2, K.mul_comm m K.one, K.one_mul] at b
  exact b

end WilsonVolC

#print axioms WilsonVolC.Z_geC
#print axioms WilsonVolC.Z_posC
#print axioms WilsonVolC.Ew_geC
