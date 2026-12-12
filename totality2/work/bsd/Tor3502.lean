/-
  bsd/Tor3502.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 3502, ps = [2, 17, 103] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td3502, tr3502, h0n_3502, hn0_3502, hm0_3502, H3502
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor3502
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n3502 : Q := nz 3502
def tK : List Bool := [true, true, true]
def fK : List Bool := [false, true, true]
def P3502 : List Nat := [2, 17, 103]

theorem negQ_n : negQ n3502 = normQ (-3502) 1 one_pos' := negQ_nz 3502

theorem e0n : sub ratR zeroQ n3502 = castQ (clsL true P3502 tK * (1 * 1)) := cvalI 0 3502 _ rfl
theorem e0m : sub ratR zeroQ (negQ n3502) = castQ (clsL false P3502 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-3502) _ rfl
theorem en0 : sub ratR n3502 zeroQ = castQ (clsL false P3502 tK * (1 * 1)) := cvalI 3502 0 _ rfl
theorem enm : sub ratR n3502 (negQ n3502) = castQ (clsL false P3502 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 3502 (-3502) _ rfl
theorem em0 : sub ratR (negQ n3502) zeroQ = castQ (clsL true P3502 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-3502) 0 _ rfl
theorem emn : sub ratR (negQ n3502) n3502 = castQ (clsL true P3502 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-3502) 3502 _ rfl

/-- **The torsion data of E_3502.** -/
def td3502 : TorData n3502 P3502 where
  k0n := true
  b0n := tK
  m0n := 1
  k0m := false
  b0m := tK
  m0m := 1
  kn0 := false
  bn0 := tK
  mn0 := 1
  knm := false
  bnm := fK
  mnm := 2
  km0 := true
  bm0 := tK
  mm0 := 1
  kmn := true
  bmn := fK
  mmn := 2
  l0n := rfl
  l0m := rfl
  ln0 := rfl
  lnm := rfl
  lm0 := rfl
  lmn := rfl
  h0n := TransStep2.one_ne
  h0m := TransStep2.one_ne
  hn0 := TransStep2.one_ne
  hnm := two_ne'
  hm0 := TransStep2.one_ne
  hmn := two_ne'
  e0n := e0n
  e0m := e0m
  en0 := en0
  enm := enm
  em0 := em0
  emn := emn

theorem chk_3502 : chkL P3502 = true := rfl
theorem pos_3502 : posL P3502 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P3502) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_3502 : ∀ T : Q, sub ratR zeroQ n3502 ≠ ratR.mul T T :=
  nonsq_of P3502 chk_3502 pos_3502 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_3502 : ∀ T : Q, sub ratR n3502 zeroQ ≠ ratR.mul T T :=
  nonsq_of P3502 chk_3502 pos_3502 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_3502 : ∀ T : Q, sub ratR (negQ n3502) zeroQ ≠ ratR.mul T T :=
  nonsq_of P3502 chk_3502 pos_3502 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr3502 : TorRel n3502 P3502 td3502 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n3502 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H3502 : Hyp n3502 P3502 td3502 :=
  ⟨chk_3502, pos_3502, tr3502, n_ne, h0n_3502, hn0_3502, hm0_3502⟩

end Tor3502

#print axioms Tor3502.negQ_n
#print axioms Tor3502.e0n
#print axioms Tor3502.e0m
#print axioms Tor3502.en0
#print axioms Tor3502.enm
#print axioms Tor3502.em0
#print axioms Tor3502.emn
#print axioms Tor3502.chk_3502
#print axioms Tor3502.pos_3502
#print axioms Tor3502.tK_ne'
#print axioms Tor3502.h0n_3502
#print axioms Tor3502.hn0_3502
#print axioms Tor3502.hm0_3502
#print axioms Tor3502.tr3502
#print axioms Tor3502.n_ne
#print axioms Tor3502.H3502
