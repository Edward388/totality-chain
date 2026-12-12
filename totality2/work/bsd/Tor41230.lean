/-
  bsd/Tor41230.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 41230, ps = [2, 5, 7, 19, 31] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td41230, tr41230, h0n_41230, hn0_41230, hm0_41230, H41230
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor41230
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n41230 : Q := nz 41230
def tK : List Bool := [true, true, true, true, true]
def fK : List Bool := [false, true, true, true, true]
def P41230 : List Nat := [2, 5, 7, 19, 31]

theorem negQ_n : negQ n41230 = normQ (-41230) 1 one_pos' := negQ_nz 41230

theorem e0n : sub ratR zeroQ n41230 = castQ (clsL true P41230 tK * (1 * 1)) := cvalI 0 41230 _ rfl
theorem e0m : sub ratR zeroQ (negQ n41230) = castQ (clsL false P41230 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-41230) _ rfl
theorem en0 : sub ratR n41230 zeroQ = castQ (clsL false P41230 tK * (1 * 1)) := cvalI 41230 0 _ rfl
theorem enm : sub ratR n41230 (negQ n41230) = castQ (clsL false P41230 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 41230 (-41230) _ rfl
theorem em0 : sub ratR (negQ n41230) zeroQ = castQ (clsL true P41230 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-41230) 0 _ rfl
theorem emn : sub ratR (negQ n41230) n41230 = castQ (clsL true P41230 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-41230) 41230 _ rfl

/-- **The torsion data of E_41230.** -/
def td41230 : TorData n41230 P41230 where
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

theorem chk_41230 : chkL P41230 = true := rfl
theorem pos_41230 : posL P41230 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P41230) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_41230 : ∀ T : Q, sub ratR zeroQ n41230 ≠ ratR.mul T T :=
  nonsq_of P41230 chk_41230 pos_41230 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_41230 : ∀ T : Q, sub ratR n41230 zeroQ ≠ ratR.mul T T :=
  nonsq_of P41230 chk_41230 pos_41230 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_41230 : ∀ T : Q, sub ratR (negQ n41230) zeroQ ≠ ratR.mul T T :=
  nonsq_of P41230 chk_41230 pos_41230 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr41230 : TorRel n41230 P41230 td41230 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n41230 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H41230 : Hyp n41230 P41230 td41230 :=
  ⟨chk_41230, pos_41230, tr41230, n_ne, h0n_41230, hn0_41230, hm0_41230⟩

end Tor41230

#print axioms Tor41230.negQ_n
#print axioms Tor41230.e0n
#print axioms Tor41230.e0m
#print axioms Tor41230.en0
#print axioms Tor41230.enm
#print axioms Tor41230.em0
#print axioms Tor41230.emn
#print axioms Tor41230.chk_41230
#print axioms Tor41230.pos_41230
#print axioms Tor41230.tK_ne'
#print axioms Tor41230.h0n_41230
#print axioms Tor41230.hn0_41230
#print axioms Tor41230.hm0_41230
#print axioms Tor41230.tr41230
#print axioms Tor41230.n_ne
#print axioms Tor41230.H41230
