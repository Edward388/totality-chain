/-
  ym/ZLowN — T45C-g5 step 7: a lower bound of the truncated Wilson partition function Z_N(1) of every gauge group G
  with a Haar integral on the periodic box, at strong coupling:
      Z_N(1) ≥ m^n − T_N,     T_N = Π_p E_N(β) − E_N(nβ),
  where n is the number of plaquettes and m + Σ_{k ≤ N} a_k(β) = 1, m ≥ 0 (the normalisation of the truncated
  weights).  From Z1Low.z1_low (the code-indexed product of the truncated weights is at least m^n) and
  GapWilsonZ.d_bd (Z_N differs from that product by at most T_N).  So Z_N(1) > 0 as soon as T_N < m^n, which holds
  for all large N (TruncErr.T_small); the normalised expectations Z_N(F)/Z_N(1) of stmt/clay/WilsonG are then
  well defined.
    z_low        the bound above
    z_eventually with normalisations mf N ≥ ms ≥ 0 and c + τ ≤ ms^n (τ > 0): ∃ N0, ∀ j, c ≤ Z_{N0+j}(1)
  Lean 4 core only, no axioms.
-/
import ym.GapWilsonN
import ym.GapWilsonLim
import ym.TruncErr

namespace ZLowN

open YMChain hiding Site sites up planes tsh
open Closure Factor Seeds Degree Reach Indep Poly HaarE HaarPolyE DupAlgHE LibRat Open.YangMills Open.YangMillsC
  Open.YangMillsC.RatORing LibRing GapWilson GapWilsonZ TorusFar TorusDeg TorusSh TorusSites WilsonMatch

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **the partition function is bounded below** -/
theorem z_low (hN : 0 < G.N) (H0 : Nat) (hL : 0 < nLinks H0) (β : Q) (hβ : ratO.le ratR.zero β) (N : Nat) (m : Q)
    (hmε : ratR.add m (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)) = ratR.one)
    (hm : ratO.le ratR.zero m) :
    ratO.le (ratR.add (LinkIntegral.pwR ratR m (plaqL H0).length)
        (ratR.neg (ratR.add (ExpProdE.prodR ratR ExpRat.cfQ N (fun _ => β) (plaqL H0).length)
          (ratR.neg (ExpProdE.expR ratR ExpRat.cfQ N (ExpProdE.sumR ratR (fun _ => β) (plaqL H0).length))))))
      (ZNG G h H0 β (mpC ratR.one) N) := by
  have b1 : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) ratR.one (mpC ratR.one) := bd_one G h hh (nLinks H0)
  have d1 := d_bd G h hh H0 hN hL β hβ N _ b1
  have hlow := Z1Low.z1_low ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) one_nn (wpF G H0)
    (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1) m
    (fun i => (bd_wpF G h hh H0 hN i).1) (fun i => (bd_wpF G h hh H0 hN i).2) (aT_nn β hβ) hmε hm
    (ProdBridgeE.allT (plaqL H0).length)
  have hlow2 := GapWilsonN.le_rw_left _ _ _ (congrArg (LinkIntegral.pwR ratR m) (GapWilsonN.cnt_allT _)) hlow
  have hlow3 : ratO.le (LinkIntegral.pwR ratR m (plaqL H0).length)
      (ZxE ratR ratO (HaarGenE.haarGen G h hh (nLinks H0))
        (wC ratR ratO (HaarGenE.haarGen G h hh (nLinks H0))
          (fun i => PowCertE.sumC ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (ProdBridgeE.aT ratR ExpRat.cfQ β)
            (wpF G H0 i) (N + 1)) ratR.one) (ProdBridgeE.allT (plaqL H0).length) (mpC ratR.one)) := hlow2
  generalize ZxE ratR ratO (HaarGenE.haarGen G h hh (nLinks H0))
      (wC ratR ratO (HaarGenE.haarGen G h hh (nLinks H0))
        (fun i => PowCertE.sumC ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (ProdBridgeE.aT ratR ExpRat.cfQ β)
          (wpF G H0 i) (N + 1)) ratR.one) (ProdBridgeE.allT (plaqL H0).length) (mpC ratR.one) = X at d1 hlow3
  generalize ExpProdE.prodR ratR ExpRat.cfQ N (fun _ => β) (plaqL H0).length = A at d1 ⊢
  generalize ExpProdE.expR ratR ExpRat.cfQ N (ExpProdE.sumR ratR (fun _ => β) (plaqL H0).length) = B at d1 ⊢
  generalize ZNG G h H0 β (mpC ratR.one) N = Z at d1 ⊢
  generalize LinkIntegral.pwR ratR m (plaqL H0).length = P at hlow3 ⊢
  exact RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ (by lib_ring)
    (TMZ.nn_add ratR ratO _ _ d1.1 (TMZ.nn_sub_of_le ratR ratO _ _ hlow3)))

include hh in
/-- **the partition function stays above c at all large orders** -/
theorem z_eventually (hN : 0 < G.N) (H0 : Nat) (hL : 0 < nLinks H0) (P : Nat) (hP : (plaqL H0).length = P + 1)
    (β : Q) (hβ : ratPos.nn β) (mf : Nat → Q) (ms : Q)
    (hmε : ∀ N, ratR.add (mf N) (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)) = ratR.one)
    (hms : ratO.le ratR.zero ms) (hmsN : ∀ N, ratO.le ms (mf N))
    (c τ : Q) (hτ : ratPos.nn τ) (hτ0 : τ ≠ ratR.zero)
    (hcτ : ratO.le (ratR.add c τ) (LinkIntegral.pwR ratR ms (plaqL H0).length)) :
    ∃ N0, ∀ j, ratO.le c (ZNG G h H0 β (mpC ratR.one) (N0 + j)) := by
  have hβ' : ratO.le ratR.zero β := nn_of_eq (by unfold sub; lib_ring) hβ
  obtain ⟨N0, hN0⟩ := TruncErr.T_small β τ hβ hτ hτ0 P
  refine ⟨N0, fun j => ?_⟩
  have hz := z_low G h hh hN H0 hL β hβ' (N0 + j) (mf (N0 + j)) (hmε _) (ratO.le_trans _ _ _ hms (hmsN _))
  have hpw := GapWilsonLim.pw_mono' ratR ratO one_nn ms (mf (N0 + j)) hms (hmsN _) (plaqL H0).length
  have hT := hN0 j
  rw [← hP] at hT
  have hT' : ratO.le (ratR.add (ExpProdE.prodR ratR ExpRat.cfQ (N0 + j) (fun _ => β) (plaqL H0).length)
      (ratR.neg (ExpProdE.expR ratR ExpRat.cfQ (N0 + j) (ExpProdE.sumR ratR (fun _ => β) (plaqL H0).length)))) τ := hT
  generalize ExpProdE.prodR ratR ExpRat.cfQ (N0 + j) (fun _ => β) (plaqL H0).length = A at hz hT'
  generalize ExpProdE.expR ratR ExpRat.cfQ (N0 + j) (ExpProdE.sumR ratR (fun _ => β) (plaqL H0).length) = B at hz hT'
  generalize ZNG G h H0 β (mpC ratR.one) (N0 + j) = Z at hz ⊢
  generalize LinkIntegral.pwR ratR ms (plaqL H0).length = S at hpw hcτ
  generalize LinkIntegral.pwR ratR (mf (N0 + j)) (plaqL H0).length = S' at hpw hz
  exact RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ (by lib_ring)
    (TMZ.nn_add ratR ratO _ _ (TMZ.nn_add ratR ratO _ _ (TMZ.nn_sub_of_le ratR ratO _ _ hz)
      (TMZ.nn_sub_of_le ratR ratO _ _ hpw))
      (TMZ.nn_add ratR ratO _ _ (TMZ.nn_sub_of_le ratR ratO _ _ hcτ) (TMZ.nn_sub_of_le ratR ratO _ _ hT'))))

end

end ZLowN

#print axioms ZLowN.z_low
#print axioms ZLowN.z_eventually
