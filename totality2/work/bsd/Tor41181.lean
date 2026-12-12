/-
  bsd/Tor41181.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 41181, ps = [2, 3, 7, 37, 53] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td41181, tr41181, h0n_41181, hn0_41181, hm0_41181, H41181
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor41181
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n41181 : Q := nz 41181
def tK : List Bool := [false, true, true, true, true]
def fK : List Bool := [true, true, true, true, true]
def P41181 : List Nat := [2, 3, 7, 37, 53]

theorem negQ_n : negQ n41181 = normQ (-41181) 1 one_pos' := negQ_nz 41181

theorem e0n : sub ratR zeroQ n41181 = castQ (clsL true P41181 tK * (1 * 1)) := cvalI 0 41181 _ rfl
theorem e0m : sub ratR zeroQ (negQ n41181) = castQ (clsL false P41181 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-41181) _ rfl
theorem en0 : sub ratR n41181 zeroQ = castQ (clsL false P41181 tK * (1 * 1)) := cvalI 41181 0 _ rfl
theorem enm : sub ratR n41181 (negQ n41181) = castQ (clsL false P41181 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 41181 (-41181) _ rfl
theorem em0 : sub ratR (negQ n41181) zeroQ = castQ (clsL true P41181 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-41181) 0 _ rfl
theorem emn : sub ratR (negQ n41181) n41181 = castQ (clsL true P41181 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-41181) 41181 _ rfl

/-- **The torsion data of E_41181.** -/
def td41181 : TorData n41181 P41181 where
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

theorem chk_41181 : chkL P41181 = true := rfl
theorem pos_41181 : posL P41181 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P41181) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_41181 : ∀ T : Q, sub ratR zeroQ n41181 ≠ ratR.mul T T :=
  nonsq_of P41181 chk_41181 pos_41181 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_41181 : ∀ T : Q, sub ratR n41181 zeroQ ≠ ratR.mul T T :=
  nonsq_of P41181 chk_41181 pos_41181 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_41181 : ∀ T : Q, sub ratR (negQ n41181) zeroQ ≠ ratR.mul T T :=
  nonsq_of P41181 chk_41181 pos_41181 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr41181 : TorRel n41181 P41181 td41181 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n41181 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H41181 : Hyp n41181 P41181 td41181 :=
  ⟨chk_41181, pos_41181, tr41181, n_ne, h0n_41181, hn0_41181, hm0_41181⟩

end Tor41181

#print axioms Tor41181.negQ_n
#print axioms Tor41181.e0n
#print axioms Tor41181.e0m
#print axioms Tor41181.en0
#print axioms Tor41181.enm
#print axioms Tor41181.em0
#print axioms Tor41181.emn
#print axioms Tor41181.chk_41181
#print axioms Tor41181.pos_41181
#print axioms Tor41181.tK_ne'
#print axioms Tor41181.h0n_41181
#print axioms Tor41181.hn0_41181
#print axioms Tor41181.hm0_41181
#print axioms Tor41181.tr41181
#print axioms Tor41181.n_ne
#print axioms Tor41181.H41181
