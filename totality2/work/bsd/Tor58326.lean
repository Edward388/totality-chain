/-
  bsd/Tor58326.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 58326, ps = [2, 3, 9721] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td58326, tr58326, h0n_58326, hn0_58326, hm0_58326, H58326
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor58326
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n58326 : Q := nz 58326
def tK : List Bool := [true, true, true]
def fK : List Bool := [false, true, true]
def P58326 : List Nat := [2, 3, 9721]

theorem negQ_n : negQ n58326 = normQ (-58326) 1 one_pos' := negQ_nz 58326

theorem e0n : sub ratR zeroQ n58326 = castQ (clsL true P58326 tK * (1 * 1)) := cvalI 0 58326 _ rfl
theorem e0m : sub ratR zeroQ (negQ n58326) = castQ (clsL false P58326 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-58326) _ rfl
theorem en0 : sub ratR n58326 zeroQ = castQ (clsL false P58326 tK * (1 * 1)) := cvalI 58326 0 _ rfl
theorem enm : sub ratR n58326 (negQ n58326) = castQ (clsL false P58326 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 58326 (-58326) _ rfl
theorem em0 : sub ratR (negQ n58326) zeroQ = castQ (clsL true P58326 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-58326) 0 _ rfl
theorem emn : sub ratR (negQ n58326) n58326 = castQ (clsL true P58326 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-58326) 58326 _ rfl

/-- **The torsion data of E_58326.** -/
def td58326 : TorData n58326 P58326 where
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

theorem chk_58326 : chkL P58326 = true := rfl
theorem pos_58326 : posL P58326 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P58326) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_58326 : ∀ T : Q, sub ratR zeroQ n58326 ≠ ratR.mul T T :=
  nonsq_of P58326 chk_58326 pos_58326 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_58326 : ∀ T : Q, sub ratR n58326 zeroQ ≠ ratR.mul T T :=
  nonsq_of P58326 chk_58326 pos_58326 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_58326 : ∀ T : Q, sub ratR (negQ n58326) zeroQ ≠ ratR.mul T T :=
  nonsq_of P58326 chk_58326 pos_58326 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr58326 : TorRel n58326 P58326 td58326 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n58326 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H58326 : Hyp n58326 P58326 td58326 :=
  ⟨chk_58326, pos_58326, tr58326, n_ne, h0n_58326, hn0_58326, hm0_58326⟩

end Tor58326

#print axioms Tor58326.negQ_n
#print axioms Tor58326.e0n
#print axioms Tor58326.e0m
#print axioms Tor58326.en0
#print axioms Tor58326.enm
#print axioms Tor58326.em0
#print axioms Tor58326.emn
#print axioms Tor58326.chk_58326
#print axioms Tor58326.pos_58326
#print axioms Tor58326.tK_ne'
#print axioms Tor58326.h0n_58326
#print axioms Tor58326.hn0_58326
#print axioms Tor58326.hm0_58326
#print axioms Tor58326.tr58326
#print axioms Tor58326.n_ne
#print axioms Tor58326.H58326
