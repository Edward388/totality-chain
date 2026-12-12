/-
  ym/Z1Low — T45C-g1 step 50 (the normalisation is bounded below): for the truncated weights
  w_i = 1 + Σ_{k<n} a_k w_i^k of ym/TruncGap, with |w_i| ≤ 1 certified, a_k ≥ 0 and m + Σ_{k<n} a_k = 1, m ≥ 0,
      m^{|M|} ≤ Z(1) = I(Π_{i ∈ M} w_i)
  over every code-indexed certified Haar structure (ym/HaarE): each weight is ≥ m (certified) and
  ym/ProdSOSE.cert_prodC_ge multiplies the bounds.
    cert_wm   Cert(w_i − m)
    z1_low    the bound above
-/
import ym.TruncGap
import ym.RatioGap

namespace Z1Low

open YMChain GKS LinkIntegral LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Expand Approx Poly Signed
  Dup DupAlg AreaG Join Reach HaarE HaarPolyE ProdSOSE AreaE DupHE DupAlgHE GapG GapHE

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {G : Type} {L : Nat} (H : HaarE K O G L)

theorem cert_wm (h1 : O.le K.zero K.one) (wp : Nat → H.A) (a : Nat → R) (n : Nat) (m : R)
    (hwm : ∀ i, H.Cert (H.add (H.const K.one) (H.neg (wp i)))) (hwp : ∀ i, H.Cert (H.add (H.const K.one) (wp i)))
    (ha : ∀ k, O.le K.zero (a k)) (hmε : K.add m (PowCertE.sumA K a n) = K.one) (i : Nat) :
    H.Cert (H.add (H.add (H.const K.one) (PowCertE.sumC K O H a (wp i) n)) (H.neg (H.const m))) := by
  have hc := PowCertE.cert_sumC K O H h1 (wp i) (hwm i) (hwp i) a ha n
  exact H.cert_ext _ _ (fun c => by
      ev_norm
      generalize H.ev (PowCertE.sumC K O H a (wp i) n) c = z
      rw [← hmε]
      lib_ring) hc.2

/-- **the truncated normalisation is at least m^{|M|}** -/
theorem z1_low (h1 : O.le K.zero K.one) (wp : Nat → H.A) (a : Nat → R) (n : Nat) (m : R)
    (hwm : ∀ i, H.Cert (H.add (H.const K.one) (H.neg (wp i)))) (hwp : ∀ i, H.Cert (H.add (H.const K.one) (wp i)))
    (ha : ∀ k, O.le K.zero (a k)) (hmε : K.add m (PowCertE.sumA K a n) = K.one) (hm : O.le K.zero m)
    (M : List Bool) :
    O.le (pwR K m (cnt M))
      (ZxE K O H (wC K O H (fun i => PowCertE.sumC K O H a (wp i) n) K.one) M (H.const K.one)) := by
  have c := ProdSOSE.cert_prodC_ge K O H (wC K O H (fun i => PowCertE.sumC K O H a (wp i) n) K.one) m hm
    (fun i => cert_wm K O H h1 wp a n m hwm hwp ha hmε i) 0 M
  have p := H.I_pos _ c
  rw [H.I_add, I_neg K O H, I_const K O H] at p
  have e : ZxE K O H (wC K O H (fun i => PowCertE.sumC K O H a (wp i) n) K.one) M (H.const K.one)
      = H.I (prodC K O H (wC K O H (fun i => PowCertE.sumC K O H a (wp i) n) K.one) 0 M) := by
    unfold ZxE
    apply H.I_ext
    intro y
    ev_norm
    generalize H.ev (prodC K O H (wC K O H (fun i => PowCertE.sumC K O H a (wp i) n) K.one) 0 M) y = t
    lib_ring
  rw [e]
  exact RatioGap.le_of_sub K O _ _ p

end Z1Low

#print axioms Z1Low.cert_wm
#print axioms Z1Low.z1_low
