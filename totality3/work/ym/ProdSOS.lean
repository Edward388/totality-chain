/-
  ym/ProdSOS — T45C-g1 step 2: certified versions of the link-weight product bounds of ym/PosRatio over a certified
  Haar structure (ym/HaarSOS):
    cert_prodW      certified weights  ⇒  certified product Π w
    cert_prodW_ge   certified w_k − m, m ≥ 0  ⇒  certified Π_Y w − m^{|Y|}   (telescoping: wP − m·M = (w − m)P + m(P − M))
    cert_prodW_le   certified 1 − w_k, certified w_k  ⇒  certified 1 − Π_Y w
  Lean 4 core only, no axioms.
-/
import ym.HaarSOS
import lib.RingTac

namespace ProdSOS

open YMChain PosRatio LinkIntegral Closure HaarSOS

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {G : Type} {L : Nat} (H : HaarC K O G L)

/-- certified weights give a certified product -/
theorem cert_prodW (w : Nat → List G → R) (hw : ∀ i, H.Cert (w i)) : ∀ (k : Nat) (A : List Bool),
    H.Cert (prodW K w k A)
  | _, [] => H.cert_const K.one (zero_le_one K O)
  | k, true :: A => H.cert_mul (w k) (prodW K w (k + 1) A) (hw k) (cert_prodW w hw (k + 1) A)
  | k, false :: A => H.cert_mul (fun _ => K.one) (prodW K w (k + 1) A) (H.cert_const K.one (zero_le_one K O))
      (cert_prodW w hw (k + 1) A)

/-- w = (w − m) + m is certified when w − m is and m ≥ 0 -/
theorem cert_of_sub (f : List G → R) (m : R) (hm : O.le K.zero m) (h : H.Cert (fun c => K.add (f c) (K.neg m))) :
    H.Cert f :=
  H.cert_ext _ _ (fun c => by
    show K.add (K.add (f c) (K.neg m)) m = f c
    lib_ring) (H.cert_add _ _ h (H.cert_const m hm))

/-- **certified lower bound of a product**: Π_Y w − m^{|Y|} -/
theorem cert_prodW_ge (w : Nat → List G → R) (m : R) (hm : O.le K.zero m)
    (hw : ∀ k, H.Cert (fun c => K.add (w k c) (K.neg m))) : ∀ (k : Nat) (Y : List Bool),
    H.Cert (fun c => K.add (prodW K w k Y c) (K.neg (pwR K m (cnt Y))))
  | _, [] => H.cert_ext (fun _ => K.zero) _ (fun _ => by
      show K.zero = K.add K.one (K.neg K.one)
      lib_ring) (H.cert_const K.zero (O.le_refl _))
  | k, true :: Y => by
    have hP := cert_prodW K O H w (fun i => cert_of_sub K O H (w i) m hm (hw i)) (k + 1) Y
    have A := H.cert_mul _ _ (hw k) hP
    have B := H.cert_mul _ _ (H.cert_const m hm) (cert_prodW_ge w m hm hw (k + 1) Y)
    refine H.cert_ext _ _ (fun c => ?_) (H.cert_add _ _ A B)
    show K.add (K.mul (K.add (w k c) (K.neg m)) (prodW K w (k + 1) Y c))
        (K.mul m (K.add (prodW K w (k + 1) Y c) (K.neg (pwR K m (cnt Y))))) =
      K.add (K.mul (w k c) (prodW K w (k + 1) Y c)) (K.neg (K.mul (pwR K m (cnt Y)) m))
    generalize prodW K w (k + 1) Y c = P; generalize pwR K m (cnt Y) = M; generalize w k c = x
    lib_ring
  | k, false :: Y => by
    refine H.cert_ext _ _ (fun c => ?_) (cert_prodW_ge w m hm hw (k + 1) Y)
    show K.add (prodW K w (k + 1) Y c) (K.neg (pwR K m (cnt Y))) =
      K.add (K.mul K.one (prodW K w (k + 1) Y c)) (K.neg (pwR K m (cnt Y)))
    generalize prodW K w (k + 1) Y c = P; generalize pwR K m (cnt Y) = M
    lib_ring

/-- **certified upper bound of a product**: 1 − Π_Y w, from certified w and 1 − w -/
theorem cert_prodW_le (w : Nat → List G → R) (hw : ∀ k, H.Cert (w k))
    (hw1 : ∀ k, H.Cert (fun c => K.add K.one (K.neg (w k c)))) : ∀ (k : Nat) (Y : List Bool),
    H.Cert (fun c => K.add K.one (K.neg (prodW K w k Y c)))
  | _, [] => H.cert_ext (fun _ => K.zero) _ (fun _ => by
      show K.zero = K.add K.one (K.neg K.one)
      lib_ring) (H.cert_const K.zero (O.le_refl _))
  | k, true :: Y => by
    -- 1 − wP = (1 − w) + w (1 − P)
    have B := H.cert_mul _ _ (hw k) (cert_prodW_le w hw hw1 (k + 1) Y)
    refine H.cert_ext _ _ (fun c => ?_) (H.cert_add _ _ (hw1 k) B)
    show K.add (K.add K.one (K.neg (w k c))) (K.mul (w k c) (K.add K.one (K.neg (prodW K w (k + 1) Y c)))) =
      K.add K.one (K.neg (K.mul (w k c) (prodW K w (k + 1) Y c)))
    generalize prodW K w (k + 1) Y c = P; generalize w k c = x
    lib_ring
  | k, false :: Y => by
    refine H.cert_ext _ _ (fun c => ?_) (cert_prodW_le w hw hw1 (k + 1) Y)
    show K.add K.one (K.neg (prodW K w (k + 1) Y c)) = K.add K.one (K.neg (K.mul K.one (prodW K w (k + 1) Y c)))
    generalize prodW K w (k + 1) Y c = P
    lib_ring

/-- **two-sided bounds multiply**: |x| ≤ a, |y| ≤ b (certified)  ⇒  a b − x y and a b + x y certified -/
theorem cert_bnd_mul (a x b y : List G → R)
    (ha1 : H.Cert (fun c => K.add (a c) (K.neg (x c)))) (ha2 : H.Cert (fun c => K.add (a c) (x c)))
    (hb1 : H.Cert (fun c => K.add (b c) (K.neg (y c)))) (hb2 : H.Cert (fun c => K.add (b c) (y c))) :
    H.Cert (fun c => K.add (K.mul (a c) (b c)) (K.neg (K.mul (x c) (y c)))) ∧
      H.Cert (fun c => K.add (K.mul (a c) (b c)) (K.mul (x c) (y c))) := by
  constructor
  · refine H.cert_half _ (H.cert_ext _ _ (fun c => ?_) (H.cert_add _ _ (H.cert_mul _ _ ha1 hb2) (H.cert_mul _ _ ha2 hb1)))
    show K.add (K.mul (K.add (a c) (K.neg (x c))) (K.add (b c) (y c)))
        (K.mul (K.add (a c) (x c)) (K.add (b c) (K.neg (y c)))) =
      K.add (K.add (K.mul (a c) (b c)) (K.neg (K.mul (x c) (y c)))) (K.add (K.mul (a c) (b c)) (K.neg (K.mul (x c) (y c))))
    generalize a c = A; generalize x c = X; generalize b c = B; generalize y c = Y
    lib_ring
  · refine H.cert_half _ (H.cert_ext _ _ (fun c => ?_) (H.cert_add _ _ (H.cert_mul _ _ ha1 hb1) (H.cert_mul _ _ ha2 hb2)))
    show K.add (K.mul (K.add (a c) (K.neg (x c))) (K.add (b c) (K.neg (y c))))
        (K.mul (K.add (a c) (x c)) (K.add (b c) (y c))) =
      K.add (K.add (K.mul (a c) (b c)) (K.mul (x c) (y c))) (K.add (K.mul (a c) (b c)) (K.mul (x c) (y c)))
    generalize a c = A; generalize x c = X; generalize b c = B; generalize y c = Y
    lib_ring

end ProdSOS

#print axioms ProdSOS.cert_prodW
#print axioms ProdSOS.cert_of_sub
#print axioms ProdSOS.cert_prodW_ge
#print axioms ProdSOS.cert_prodW_le
#print axioms ProdSOS.cert_bnd_mul
