/-
  bsd/Tor73151.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 73151, ps = [2, 13, 17, 331] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td73151, tr73151, h0n_73151, hn0_73151, hm0_73151, H73151
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor73151
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n73151 : Q := nz 73151
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P73151 : List Nat := [2, 13, 17, 331]

theorem negQ_n : negQ n73151 = normQ (-73151) 1 one_pos' := negQ_nz 73151

theorem e0n : sub ratR zeroQ n73151 = castQ (clsL true P73151 tK * (1 * 1)) := cvalI 0 73151 _ rfl
theorem e0m : sub ratR zeroQ (negQ n73151) = castQ (clsL false P73151 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-73151) _ rfl
theorem en0 : sub ratR n73151 zeroQ = castQ (clsL false P73151 tK * (1 * 1)) := cvalI 73151 0 _ rfl
theorem enm : sub ratR n73151 (negQ n73151) = castQ (clsL false P73151 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 73151 (-73151) _ rfl
theorem em0 : sub ratR (negQ n73151) zeroQ = castQ (clsL true P73151 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-73151) 0 _ rfl
theorem emn : sub ratR (negQ n73151) n73151 = castQ (clsL true P73151 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-73151) 73151 _ rfl

/-- **The torsion data of E_73151.** -/
def td73151 : TorData n73151 P73151 where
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
  mnm := 1
  km0 := true
  bm0 := tK
  mm0 := 1
  kmn := true
  bmn := fK
  mmn := 1
  l0n := rfl
  l0m := rfl
  ln0 := rfl
  lnm := rfl
  lm0 := rfl
  lmn := rfl
  h0n := TransStep2.one_ne
  h0m := TransStep2.one_ne
  hn0 := TransStep2.one_ne
  hnm := TransStep2.one_ne
  hm0 := TransStep2.one_ne
  hmn := TransStep2.one_ne
  e0n := e0n
  e0m := e0m
  en0 := en0
  enm := enm
  em0 := em0
  emn := emn

theorem chk_73151 : chkL P73151 = true := rfl
theorem pos_73151 : posL P73151 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P73151) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_73151 : ∀ T : Q, sub ratR zeroQ n73151 ≠ ratR.mul T T :=
  nonsq_of P73151 chk_73151 pos_73151 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_73151 : ∀ T : Q, sub ratR n73151 zeroQ ≠ ratR.mul T T :=
  nonsq_of P73151 chk_73151 pos_73151 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_73151 : ∀ T : Q, sub ratR (negQ n73151) zeroQ ≠ ratR.mul T T :=
  nonsq_of P73151 chk_73151 pos_73151 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr73151 : TorRel n73151 P73151 td73151 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n73151 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H73151 : Hyp n73151 P73151 td73151 :=
  ⟨chk_73151, pos_73151, tr73151, n_ne, h0n_73151, hn0_73151, hm0_73151⟩

end Tor73151

#print axioms Tor73151.negQ_n
#print axioms Tor73151.e0n
#print axioms Tor73151.e0m
#print axioms Tor73151.en0
#print axioms Tor73151.enm
#print axioms Tor73151.em0
#print axioms Tor73151.emn
#print axioms Tor73151.chk_73151
#print axioms Tor73151.pos_73151
#print axioms Tor73151.tK_ne'
#print axioms Tor73151.h0n_73151
#print axioms Tor73151.hn0_73151
#print axioms Tor73151.hm0_73151
#print axioms Tor73151.tr73151
#print axioms Tor73151.n_ne
#print axioms Tor73151.H73151
