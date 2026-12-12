/-
  bsd/Tor65535.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 65535, ps = [2, 3, 5, 17, 257] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td65535, tr65535, h0n_65535, hn0_65535, hm0_65535, H65535
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor65535
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n65535 : Q := nz 65535
def tK : List Bool := [false, true, true, true, true]
def fK : List Bool := [true, true, true, true, true]
def P65535 : List Nat := [2, 3, 5, 17, 257]

theorem negQ_n : negQ n65535 = normQ (-65535) 1 one_pos' := negQ_nz 65535

theorem e0n : sub ratR zeroQ n65535 = castQ (clsL true P65535 tK * (1 * 1)) := cvalI 0 65535 _ rfl
theorem e0m : sub ratR zeroQ (negQ n65535) = castQ (clsL false P65535 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-65535) _ rfl
theorem en0 : sub ratR n65535 zeroQ = castQ (clsL false P65535 tK * (1 * 1)) := cvalI 65535 0 _ rfl
theorem enm : sub ratR n65535 (negQ n65535) = castQ (clsL false P65535 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 65535 (-65535) _ rfl
theorem em0 : sub ratR (negQ n65535) zeroQ = castQ (clsL true P65535 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-65535) 0 _ rfl
theorem emn : sub ratR (negQ n65535) n65535 = castQ (clsL true P65535 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-65535) 65535 _ rfl

/-- **The torsion data of E_65535.** -/
def td65535 : TorData n65535 P65535 where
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

theorem chk_65535 : chkL P65535 = true := rfl
theorem pos_65535 : posL P65535 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P65535) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_65535 : ∀ T : Q, sub ratR zeroQ n65535 ≠ ratR.mul T T :=
  nonsq_of P65535 chk_65535 pos_65535 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_65535 : ∀ T : Q, sub ratR n65535 zeroQ ≠ ratR.mul T T :=
  nonsq_of P65535 chk_65535 pos_65535 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_65535 : ∀ T : Q, sub ratR (negQ n65535) zeroQ ≠ ratR.mul T T :=
  nonsq_of P65535 chk_65535 pos_65535 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr65535 : TorRel n65535 P65535 td65535 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n65535 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H65535 : Hyp n65535 P65535 td65535 :=
  ⟨chk_65535, pos_65535, tr65535, n_ne, h0n_65535, hn0_65535, hm0_65535⟩

end Tor65535

#print axioms Tor65535.negQ_n
#print axioms Tor65535.e0n
#print axioms Tor65535.e0m
#print axioms Tor65535.en0
#print axioms Tor65535.enm
#print axioms Tor65535.em0
#print axioms Tor65535.emn
#print axioms Tor65535.chk_65535
#print axioms Tor65535.pos_65535
#print axioms Tor65535.tK_ne'
#print axioms Tor65535.h0n_65535
#print axioms Tor65535.hn0_65535
#print axioms Tor65535.hm0_65535
#print axioms Tor65535.tr65535
#print axioms Tor65535.n_ne
#print axioms Tor65535.H65535
