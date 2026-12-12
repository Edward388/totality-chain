/-
  ym/ProdSOSE — T45C-g1 step 11: ym/ProdSOS over a code-indexed Haar structure (ym/HaarE): certified bounds of the
  code product of the weights (ym/HaarPolyE.prodC).  A certified difference a − b is the code add a (neg b).
    cert_prodC      certified weights  ⇒  certified product
    cert_of_subE    w − m certified, m ≥ 0  ⇒  w certified
    cert_prodC_ge   certified w_k − m, m ≥ 0  ⇒  certified Π_Y w − m^{|Y|}
    cert_bnd_mulE   |x| ≤ a, |y| ≤ b certified  ⇒  a b ∓ x y certified
  Lean 4 core only, no axioms.
-/
import ym.HaarPolyE
import lib.RingTac

namespace ProdSOSE

open YMChain PosRatio LinkIntegral Closure HaarE HaarPolyE

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {G : Type} {L : Nat} (H : HaarE K O G L)

theorem prodC_t (w : Nat → H.A) (k : Nat) (A : List Bool) :
    prodC K O H w k (true :: A) = H.mul (w k) (prodC K O H w (k + 1) A) := rfl

theorem prodC_f (w : Nat → H.A) (k : Nat) (A : List Bool) :
    prodC K O H w k (false :: A) = H.mul (H.const K.one) (prodC K O H w (k + 1) A) := rfl

/-- certified weights give a certified product -/
theorem cert_prodC (w : Nat → H.A) (hw : ∀ i, H.Cert (w i)) : ∀ (k : Nat) (A : List Bool),
    H.Cert (prodC K O H w k A)
  | _, [] => H.cert_const K.one (HaarSOS.zero_le_one K O)
  | k, true :: A => H.cert_mul (w k) _ (hw k) (cert_prodC w hw (k + 1) A)
  | k, false :: A => H.cert_mul (H.const K.one) _ (H.cert_const K.one (HaarSOS.zero_le_one K O))
      (cert_prodC w hw (k + 1) A)

/-- w = (w − m) + m is certified when w − m is and m ≥ 0 -/
theorem cert_of_subE (a : H.A) (m : R) (hm : O.le K.zero m) (h : H.Cert (H.add a (H.neg (H.const m)))) :
    H.Cert a :=
  H.cert_ext _ _ (fun c => by
    ev_norm
    generalize H.ev a c = x
    lib_ring) (H.cert_add _ _ h (H.cert_const m hm))

/-- **certified lower bound of a product**: Π_Y w − m^{|Y|} -/
theorem cert_prodC_ge (w : Nat → H.A) (m : R) (hm : O.le K.zero m)
    (hw : ∀ k, H.Cert (H.add (w k) (H.neg (H.const m)))) : ∀ (k : Nat) (Y : List Bool),
    H.Cert (H.add (prodC K O H w k Y) (H.neg (H.const (pwR K m (cnt Y)))))
  | _, [] => H.cert_ext (H.const K.zero) _ (fun c => by
      show H.ev (H.const K.zero) c = H.ev (H.add (H.const K.one) (H.neg (H.const K.one))) c
      ev_norm
      lib_ring) (H.cert_const K.zero (O.le_refl _))
  | k, true :: Y => by
    have hP := cert_prodC K O H w (fun i => cert_of_subE K O H (w i) m hm (hw i)) (k + 1) Y
    have A := H.cert_mul _ _ (hw k) hP
    have B := H.cert_mul _ _ (H.cert_const m hm) (cert_prodC_ge w m hm hw (k + 1) Y)
    refine H.cert_ext _ _ (fun c => ?_) (H.cert_add _ _ A B)
    have e : pwR K m (cnt (true :: Y)) = K.mul (pwR K m (cnt Y)) m := rfl
    rw [prodC_t]
    ev_norm
    rw [e]
    generalize H.ev (prodC K O H w (k + 1) Y) c = P; generalize pwR K m (cnt Y) = M; generalize H.ev (w k) c = x
    lib_ring
  | k, false :: Y => by
    refine H.cert_ext _ _ (fun c => ?_) (cert_prodC_ge w m hm hw (k + 1) Y)
    have e : pwR K m (cnt (false :: Y)) = pwR K m (cnt Y) := rfl
    rw [prodC_f]
    ev_norm
    rw [e]
    generalize H.ev (prodC K O H w (k + 1) Y) c = P; generalize pwR K m (cnt Y) = M
    lib_ring

/-- **two-sided bounds multiply** -/
theorem cert_bnd_mulE (a x b y : H.A)
    (ha1 : H.Cert (H.add a (H.neg x))) (ha2 : H.Cert (H.add a x))
    (hb1 : H.Cert (H.add b (H.neg y))) (hb2 : H.Cert (H.add b y)) :
    H.Cert (H.add (H.mul a b) (H.neg (H.mul x y))) ∧ H.Cert (H.add (H.mul a b) (H.mul x y)) := by
  constructor
  · refine H.cert_half _ (H.cert_ext _ _ (fun c => ?_) (H.cert_add _ _ (H.cert_mul _ _ ha1 hb2) (H.cert_mul _ _ ha2 hb1)))
    ev_norm
    generalize H.ev a c = A; generalize H.ev x c = X; generalize H.ev b c = B; generalize H.ev y c = Y
    lib_ring
  · refine H.cert_half _ (H.cert_ext _ _ (fun c => ?_) (H.cert_add _ _ (H.cert_mul _ _ ha1 hb1) (H.cert_mul _ _ ha2 hb2)))
    ev_norm
    generalize H.ev a c = A; generalize H.ev x c = X; generalize H.ev b c = B; generalize H.ev y c = Y
    lib_ring

end ProdSOSE

#print axioms ProdSOSE.cert_prodC
#print axioms ProdSOSE.cert_of_subE
#print axioms ProdSOSE.cert_prodC_ge
#print axioms ProdSOSE.cert_bnd_mulE
