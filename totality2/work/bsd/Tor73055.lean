/-
  bsd/Tor73055.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 73055, ps = [2, 5, 19, 769] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td73055, tr73055, h0n_73055, hn0_73055, hm0_73055, H73055
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor73055
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n73055 : Q := nz 73055
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P73055 : List Nat := [2, 5, 19, 769]

theorem negQ_n : negQ n73055 = normQ (-73055) 1 one_pos' := negQ_nz 73055

theorem e0n : sub ratR zeroQ n73055 = castQ (clsL true P73055 tK * (1 * 1)) := cvalI 0 73055 _ rfl
theorem e0m : sub ratR zeroQ (negQ n73055) = castQ (clsL false P73055 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-73055) _ rfl
theorem en0 : sub ratR n73055 zeroQ = castQ (clsL false P73055 tK * (1 * 1)) := cvalI 73055 0 _ rfl
theorem enm : sub ratR n73055 (negQ n73055) = castQ (clsL false P73055 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 73055 (-73055) _ rfl
theorem em0 : sub ratR (negQ n73055) zeroQ = castQ (clsL true P73055 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-73055) 0 _ rfl
theorem emn : sub ratR (negQ n73055) n73055 = castQ (clsL true P73055 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-73055) 73055 _ rfl

/-- **The torsion data of E_73055.** -/
def td73055 : TorData n73055 P73055 where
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

theorem chk_73055 : chkL P73055 = true := rfl
theorem pos_73055 : posL P73055 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P73055) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_73055 : ∀ T : Q, sub ratR zeroQ n73055 ≠ ratR.mul T T :=
  nonsq_of P73055 chk_73055 pos_73055 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_73055 : ∀ T : Q, sub ratR n73055 zeroQ ≠ ratR.mul T T :=
  nonsq_of P73055 chk_73055 pos_73055 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_73055 : ∀ T : Q, sub ratR (negQ n73055) zeroQ ≠ ratR.mul T T :=
  nonsq_of P73055 chk_73055 pos_73055 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr73055 : TorRel n73055 P73055 td73055 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n73055 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H73055 : Hyp n73055 P73055 td73055 :=
  ⟨chk_73055, pos_73055, tr73055, n_ne, h0n_73055, hn0_73055, hm0_73055⟩

end Tor73055

#print axioms Tor73055.negQ_n
#print axioms Tor73055.e0n
#print axioms Tor73055.e0m
#print axioms Tor73055.en0
#print axioms Tor73055.enm
#print axioms Tor73055.em0
#print axioms Tor73055.emn
#print axioms Tor73055.chk_73055
#print axioms Tor73055.pos_73055
#print axioms Tor73055.tK_ne'
#print axioms Tor73055.h0n_73055
#print axioms Tor73055.hn0_73055
#print axioms Tor73055.hm0_73055
#print axioms Tor73055.tr73055
#print axioms Tor73055.n_ne
#print axioms Tor73055.H73055
