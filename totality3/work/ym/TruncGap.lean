/-
  ym/TruncGap — T45C-g1 step 32: the strong-coupling clustering bound of ym/GapHE.gap_HE for truncated exponential
  plaquette weights.  If 1 − w_p and 1 + w_p are certified for every plaquette and a_k ≥ 0, the weight
  1 + f_p, f_p = Σ_{k<n} a_k w_p^k, satisfies the weight hypotheses of gap_HE with c0 = 1, ε = Σ_{k<n} a_k and
  m = 1 − ε (ym/PowCertE.cert_sumC); for a_0 = 0 and a_k = β^k/k! this is the truncated Wilson weight E_n(β w_p).
    sumA_nn     Σ a_k ≥ 0
    gap_trunc   the clustering bound for the weights 1 + Σ_{k<n} a_k w_p^k
  Lean 4 core only, no axioms.
-/
import ym.GapHE
import ym.PowCertE

namespace TruncGap

open YMChain GKS LinkIntegral LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Expand Approx Poly Signed
  Dup DupAlg AreaG Join Reach HaarE HaarPolyE ProdSOSE AreaE DupHE DupAlgHE GapG GapHE

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sumA_nn (a : Nat → R) (ha : ∀ k, O.le K.zero (a k)) : ∀ n : Nat, O.le K.zero (PowCertE.sumA K a n)
  | 0 => O.le_refl _
  | n + 1 => by
    have s := O.add_le_add _ _ _ _ (sumA_nn a ha n) (ha n)
    rw [show K.add K.zero K.zero = K.zero from by lib_ring] at s
    exact s

variable {G : Type} {L : Nat} (H : HaarE K O G L)

/-- **strong-coupling clustering for the truncated exponential weights 1 + Σ_{k<n} a_k w_p^k** -/
theorem gap_trunc (DH : DupHaarE K O H) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (P : List (List Nat))
    (hP : ∀ i, i < P.length → (nthL P i).length = L)
    (p q : List Nat) (hpL : p.length = L) (hqL : q.length = L) (hpq : disjN p q)
    (wp : Nat → H.A) (a : Nat → R) (n : Nat) (Up Uq : H.A) (m κ K1 u x y : R) (Dg Rr : Nat)
    (hfd : ∀ i, depOn (spP L P i) (H.ev (PowCertE.sumC K O H a (wp i) n))) (hUp : depOn (p.map nzb) (H.ev Up))
    (hUq : depOn (q.map nzb) (H.ev Uq))
    (hwm : ∀ i, H.Cert (H.add (H.const K.one) (H.neg (wp i)))) (hwp : ∀ i, H.Cert (H.add (H.const K.one) (wp i)))
    (ha : ∀ k, O.le K.zero (a k)) (hmε : K.add m (PowCertE.sumA K a n) = K.one)
    (hm : O.le K.zero m) (hm1 : O.le m K.one)
    (hκ1 : O.le K.one κ) (hκm : K.mul κ m = K.one)
    (hK1 : O.le K.zero K1)
    (hUp1 : H.Cert (H.add (H.const K1) (H.neg Up))) (hUp2 : H.Cert (H.add (H.const K1) Up))
    (hUq1 : H.Cert (H.add (H.const K1) (H.neg Uq))) (hUq2 : H.Cert (H.add (H.const K1) Uq))
    (hu0 : O.le K.zero u) (hu1 : O.le u K.one) (hx : O.le K.zero x) (hy : O.le K.zero y)
    (hdeg : ∀ r, memL r P → cnt (P.map (fun q' => touch q' r)) ≤ Dg)
    (hsmall : O.le (K.mul (K.add (K.add (PowCertE.sumA K a n) (PowCertE.sumA K a n)) (K.mul (PowCertE.sumA K a n) (PowCertE.sumA K a n))) (pwR K (K.mul κ κ) (Dg + 1))) (K.mul u x))
    (hxy : O.le (K.mul x (pwR K (K.add K.one y) Dg)) y)
    (hfar : ∀ i, i < P.length → nthB (ball (fun r => touch r p) P Rr) i = true → touch (nthL P i) q = false)
    (M : List Bool) (hM : M.length = P.length) :
    let w : Nat → H.A := wC K O H (fun i => PowCertE.sumC K O H a (wp i) n) K.one
    let Dd := K.add (K.mul (ZxE K O H w M (H.mul Up Uq)) (ZxE K O H w M (H.const K.one)))
      (K.neg (K.mul (ZxE K O H w M Up) (ZxE K O H w M Uq)))
    let s := cnt (P.map (fun r => touch r (zadd p q)))
    let B := K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) s))
      (K.mul (pwR K (K.add K.one y) s) (pwR K u Rr))
    O.le (K.neg (K.mul B (K.mul (ZxE K O H w M (H.const K.one)) (ZxE K O H w M (H.const K.one))))) (K.add Dd Dd) ∧
      O.le (K.add Dd Dd) (K.mul B (K.mul (ZxE K O H w M (H.const K.one)) (ZxE K O H w M (H.const K.one)))) := by
  have he : O.le K.zero (PowCertE.sumA K a n) := sumA_nn K O a ha n
  have hc := fun i => PowCertE.cert_sumC K O H h1 (wp i) (hwm i) (hwp i) a ha n
  exact gap_HE K O H DH h1 h10 P hP p q hpL hqL hpq (fun i => PowCertE.sumC K O H a (wp i) n) Up Uq K.one m κ
    (PowCertE.sumA K a n) K1 u x y Dg Rr hfd hUp hUq h1 (O.le_refl _) hm hm1 hκ1 hκm
    (fun i => H.cert_ext _ _ (fun c => by
      ev_norm
      generalize H.ev (PowCertE.sumC K O H a (wp i) n) c = z
      rw [← hmε]
      lib_ring) (hc i).2)
    he (fun i => (hc i).1) (fun i => (hc i).2) hK1 hUp1 hUp2 hUq1 hUq2 hu0 hu1 hx hy hdeg hsmall hxy hfar M hM

end TruncGap

#print axioms TruncGap.sumA_nn
#print axioms TruncGap.gap_trunc
