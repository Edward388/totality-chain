/-
  bsd/Tor28221.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 28221, ps = [2, 3, 23, 409] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td28221, tr28221, h0n_28221, hn0_28221, hm0_28221, H28221
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor28221
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n28221 : Q := nz 28221
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P28221 : List Nat := [2, 3, 23, 409]

theorem negQ_n : negQ n28221 = normQ (-28221) 1 one_pos' := negQ_nz 28221

theorem e0n : sub ratR zeroQ n28221 = castQ (clsL true P28221 tK * (1 * 1)) := cvalI 0 28221 _ rfl
theorem e0m : sub ratR zeroQ (negQ n28221) = castQ (clsL false P28221 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-28221) _ rfl
theorem en0 : sub ratR n28221 zeroQ = castQ (clsL false P28221 tK * (1 * 1)) := cvalI 28221 0 _ rfl
theorem enm : sub ratR n28221 (negQ n28221) = castQ (clsL false P28221 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 28221 (-28221) _ rfl
theorem em0 : sub ratR (negQ n28221) zeroQ = castQ (clsL true P28221 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-28221) 0 _ rfl
theorem emn : sub ratR (negQ n28221) n28221 = castQ (clsL true P28221 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-28221) 28221 _ rfl

/-- **The torsion data of E_28221.** -/
def td28221 : TorData n28221 P28221 where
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

theorem chk_28221 : chkL P28221 = true := rfl
theorem pos_28221 : posL P28221 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P28221) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_28221 : ∀ T : Q, sub ratR zeroQ n28221 ≠ ratR.mul T T :=
  nonsq_of P28221 chk_28221 pos_28221 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_28221 : ∀ T : Q, sub ratR n28221 zeroQ ≠ ratR.mul T T :=
  nonsq_of P28221 chk_28221 pos_28221 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_28221 : ∀ T : Q, sub ratR (negQ n28221) zeroQ ≠ ratR.mul T T :=
  nonsq_of P28221 chk_28221 pos_28221 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr28221 : TorRel n28221 P28221 td28221 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n28221 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H28221 : Hyp n28221 P28221 td28221 :=
  ⟨chk_28221, pos_28221, tr28221, n_ne, h0n_28221, hn0_28221, hm0_28221⟩

end Tor28221

#print axioms Tor28221.negQ_n
#print axioms Tor28221.e0n
#print axioms Tor28221.e0m
#print axioms Tor28221.en0
#print axioms Tor28221.enm
#print axioms Tor28221.em0
#print axioms Tor28221.emn
#print axioms Tor28221.chk_28221
#print axioms Tor28221.pos_28221
#print axioms Tor28221.tK_ne'
#print axioms Tor28221.h0n_28221
#print axioms Tor28221.hn0_28221
#print axioms Tor28221.hm0_28221
#print axioms Tor28221.tr28221
#print axioms Tor28221.n_ne
#print axioms Tor28221.H28221
