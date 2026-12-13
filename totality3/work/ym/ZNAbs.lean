/-
  ym/ZNAbs — T45C-g5 step 7: the truncated Wilson integrals of a bounded observable are bounded by the partition
  function itself, up to twice the truncation error.  For every gauge group G with a Haar integral, the periodic box
  and an observable F certified in [−1, 1],
      −(Z_N(1) + 2T_N) ≤ Z_N(F) ≤ Z_N(1) + 2T_N,     T_N = Π_p E_N(β) − E_N(nβ).
  From ZxAbs.zx_abs (positivity of the code-indexed product of the truncated weights, which are certified ≥ m ≥ 0 by
  Z1Low.cert_wm) and GapWilsonZ.d_bd (Z_N differs from that product by at most T_N).  So the normalised
  expectations Z_N(F)/Z_N(1) are bounded by 1 + 2T_N/Z_N(1), with no constant depending on the box.
    zn_abs    the two-sided bound above
  Lean 4 core only, no axioms.
-/
import ym.ZLowN
import ym.ZxAbs

namespace ZNAbs

open YMChain hiding Site sites up planes tsh
open Closure Factor Seeds Degree Reach Indep Poly HaarE HaarPolyE DupAlgHE LibRat Open.YangMills Open.YangMillsC
  Open.YangMillsC.RatORing GapWilson GapWilsonZ TorusFar TorusDeg TorusSh TorusSites WilsonMatch

/-- the truncation error T_N = Π_p E_N(β) − E_N(nβ) -/
def TT (H0 : Nat) (β : Q) (N : Nat) : Q :=
  ratR.add (ExpProdE.prodR ratR ExpRat.cfQ N (fun _ => β) (plaqL H0).length)
    (ratR.neg (ExpProdE.expR ratR ExpRat.cfQ N (ExpProdE.sumR ratR (fun _ => β) (plaqL H0).length)))

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **a bounded observable is bounded by the partition function** -/
theorem zn_abs (hN : 0 < G.N) (H0 : Nat) (hL : 0 < nLinks H0) (β : Q) (hβ : ratO.le ratR.zero β) (N : Nat) (m : Q)
    (hmε : ratR.add m (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)) = ratR.one)
    (hm : ratO.le ratR.zero m) (F : MP)
    (hF : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) ratR.one F) :
    ratO.le (ratR.neg (ratR.add (ZNG G h H0 β (mpC ratR.one) N) (ratR.add (TT H0 β N) (TT H0 β N))))
        (ZNG G h H0 β F N) ∧
      ratO.le (ZNG G h H0 β F N) (ratR.add (ZNG G h H0 β (mpC ratR.one) N) (ratR.add (TT H0 β N) (TT H0 β N))) := by
  have b1 : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) ratR.one (mpC ratR.one) := bd_one G h hh (nLinks H0)
  have dF := d_bd G h hh H0 hN hL β hβ N F hF
  have d1 := d_bd G h hh H0 hN hL β hβ N _ b1
  have za := ZxAbs.zx_abs ratR ratO (HaarGenE.haarGen G h hh (nLinks H0))
    (wC ratR ratO (HaarGenE.haarGen G h hh (nLinks H0))
      (fun i => PowCertE.sumC ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (ProdBridgeE.aT ratR ExpRat.cfQ β)
        (wpF G H0 i) (N + 1)) ratR.one) m hm
    (fun i => Z1Low.cert_wm ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) one_nn (wpF G H0)
      (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1) m
      (fun i => (bd_wpF G h hh H0 hN i).1) (fun i => (bd_wpF G h hh H0 hN i).2) (aT_nn β hβ) hmε i)
    (ProdBridgeE.allT (plaqL H0).length) ratR.one F hF
  have za1 : ratO.le (ratR.neg (ZxE ratR ratO (HaarGenE.haarGen G h hh (nLinks H0))
      (wC ratR ratO (HaarGenE.haarGen G h hh (nLinks H0))
        (fun i => PowCertE.sumC ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (ProdBridgeE.aT ratR ExpRat.cfQ β)
          (wpF G H0 i) (N + 1)) ratR.one) (ProdBridgeE.allT (plaqL H0).length) (mpC ratR.one)))
      (ZxE ratR ratO (HaarGenE.haarGen G h hh (nLinks H0))
      (wC ratR ratO (HaarGenE.haarGen G h hh (nLinks H0))
        (fun i => PowCertE.sumC ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (ProdBridgeE.aT ratR ExpRat.cfQ β)
          (wpF G H0 i) (N + 1)) ratR.one) (ProdBridgeE.allT (plaqL H0).length) F) := za.1
  have za2 : ratO.le (ZxE ratR ratO (HaarGenE.haarGen G h hh (nLinks H0))
      (wC ratR ratO (HaarGenE.haarGen G h hh (nLinks H0))
        (fun i => PowCertE.sumC ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (ProdBridgeE.aT ratR ExpRat.cfQ β)
          (wpF G H0 i) (N + 1)) ratR.one) (ProdBridgeE.allT (plaqL H0).length) F)
      (ZxE ratR ratO (HaarGenE.haarGen G h hh (nLinks H0))
      (wC ratR ratO (HaarGenE.haarGen G h hh (nLinks H0))
        (fun i => PowCertE.sumC ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (ProdBridgeE.aT ratR ExpRat.cfQ β)
          (wpF G H0 i) (N + 1)) ratR.one) (ProdBridgeE.allT (plaqL H0).length) (mpC ratR.one)) := za.2
  generalize ZxE ratR ratO (HaarGenE.haarGen G h hh (nLinks H0))
      (wC ratR ratO (HaarGenE.haarGen G h hh (nLinks H0))
        (fun i => PowCertE.sumC ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (ProdBridgeE.aT ratR ExpRat.cfQ β)
          (wpF G H0 i) (N + 1)) ratR.one) (ProdBridgeE.allT (plaqL H0).length) F = XF at dF za1 za2
  generalize ZxE ratR ratO (HaarGenE.haarGen G h hh (nLinks H0))
      (wC ratR ratO (HaarGenE.haarGen G h hh (nLinks H0))
        (fun i => PowCertE.sumC ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (ProdBridgeE.aT ratR ExpRat.cfQ β)
          (wpF G H0 i) (N + 1)) ratR.one) (ProdBridgeE.allT (plaqL H0).length) (mpC ratR.one) = X1 at d1 za1 za2
  have hT : TMZ.AbsLe ratR ratO (TT H0 β N) (ratR.add (ZNG G h H0 β F N) (ratR.neg XF)) := dF
  have hT1 : TMZ.AbsLe ratR ratO (TT H0 β N) (ratR.add (ZNG G h H0 β (mpC ratR.one) N) (ratR.neg X1)) := d1
  generalize ZNG G h H0 β F N = ZF at hT ⊢
  generalize ZNG G h H0 β (mpC ratR.one) N = Z1 at hT1 ⊢
  generalize TT H0 β N = t at hT hT1 ⊢
  obtain ⟨a1, a2⟩ := hT
  obtain ⟨b1', _⟩ := hT1
  have c1 := TMZ.nn_sub_of_le ratR ratO _ _ za1
  have c2 := TMZ.nn_sub_of_le ratR ratO _ _ za2
  constructor
  · exact RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ (by lib_ring)
      (TMZ.nn_add ratR ratO _ _ (TMZ.nn_add ratR ratO _ _ a1 b1') c1))
  · exact RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ (by lib_ring)
      (TMZ.nn_add ratR ratO _ _ (TMZ.nn_add ratR ratO _ _ a2 b1') c2))

end

end ZNAbs

#print axioms ZNAbs.zn_abs
