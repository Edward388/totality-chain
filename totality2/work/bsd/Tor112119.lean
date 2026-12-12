/-
  bsd/Tor112119.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 112119, ps = [2, 3, 7, 19, 281] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td112119, tr112119, h0n_112119, hn0_112119, hm0_112119, H112119
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor112119
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n112119 : Q := nz 112119
def tK : List Bool := [false, true, true, true, true]
def fK : List Bool := [true, true, true, true, true]
def P112119 : List Nat := [2, 3, 7, 19, 281]

theorem negQ_n : negQ n112119 = normQ (-112119) 1 one_pos' := negQ_nz 112119

theorem e0n : sub ratR zeroQ n112119 = castQ (clsL true P112119 tK * (1 * 1)) := cvalI 0 112119 _ rfl
theorem e0m : sub ratR zeroQ (negQ n112119) = castQ (clsL false P112119 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-112119) _ rfl
theorem en0 : sub ratR n112119 zeroQ = castQ (clsL false P112119 tK * (1 * 1)) := cvalI 112119 0 _ rfl
theorem enm : sub ratR n112119 (negQ n112119) = castQ (clsL false P112119 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 112119 (-112119) _ rfl
theorem em0 : sub ratR (negQ n112119) zeroQ = castQ (clsL true P112119 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-112119) 0 _ rfl
theorem emn : sub ratR (negQ n112119) n112119 = castQ (clsL true P112119 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-112119) 112119 _ rfl

/-- **The torsion data of E_112119.** -/
def td112119 : TorData n112119 P112119 where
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

theorem chk_112119 : chkL P112119 = true := rfl
theorem pos_112119 : posL P112119 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P112119) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_112119 : ∀ T : Q, sub ratR zeroQ n112119 ≠ ratR.mul T T :=
  nonsq_of P112119 chk_112119 pos_112119 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_112119 : ∀ T : Q, sub ratR n112119 zeroQ ≠ ratR.mul T T :=
  nonsq_of P112119 chk_112119 pos_112119 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_112119 : ∀ T : Q, sub ratR (negQ n112119) zeroQ ≠ ratR.mul T T :=
  nonsq_of P112119 chk_112119 pos_112119 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr112119 : TorRel n112119 P112119 td112119 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n112119 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H112119 : Hyp n112119 P112119 td112119 :=
  ⟨chk_112119, pos_112119, tr112119, n_ne, h0n_112119, hn0_112119, hm0_112119⟩

end Tor112119

#print axioms Tor112119.negQ_n
#print axioms Tor112119.e0n
#print axioms Tor112119.e0m
#print axioms Tor112119.en0
#print axioms Tor112119.enm
#print axioms Tor112119.em0
#print axioms Tor112119.emn
#print axioms Tor112119.chk_112119
#print axioms Tor112119.pos_112119
#print axioms Tor112119.tK_ne'
#print axioms Tor112119.h0n_112119
#print axioms Tor112119.hn0_112119
#print axioms Tor112119.hm0_112119
#print axioms Tor112119.tr112119
#print axioms Tor112119.n_ne
#print axioms Tor112119.H112119
