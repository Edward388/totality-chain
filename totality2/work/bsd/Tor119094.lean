/-
  bsd/Tor119094.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 119094, ps = [2, 3, 23, 863] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td119094, tr119094, h0n_119094, hn0_119094, hm0_119094, H119094
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor119094
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n119094 : Q := nz 119094
def tK : List Bool := [true, true, true, true]
def fK : List Bool := [false, true, true, true]
def P119094 : List Nat := [2, 3, 23, 863]

theorem negQ_n : negQ n119094 = normQ (-119094) 1 one_pos' := negQ_nz 119094

theorem e0n : sub ratR zeroQ n119094 = castQ (clsL true P119094 tK * (1 * 1)) := cvalI 0 119094 _ rfl
theorem e0m : sub ratR zeroQ (negQ n119094) = castQ (clsL false P119094 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-119094) _ rfl
theorem en0 : sub ratR n119094 zeroQ = castQ (clsL false P119094 tK * (1 * 1)) := cvalI 119094 0 _ rfl
theorem enm : sub ratR n119094 (negQ n119094) = castQ (clsL false P119094 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 119094 (-119094) _ rfl
theorem em0 : sub ratR (negQ n119094) zeroQ = castQ (clsL true P119094 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-119094) 0 _ rfl
theorem emn : sub ratR (negQ n119094) n119094 = castQ (clsL true P119094 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-119094) 119094 _ rfl

/-- **The torsion data of E_119094.** -/
def td119094 : TorData n119094 P119094 where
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

theorem chk_119094 : chkL P119094 = true := rfl
theorem pos_119094 : posL P119094 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P119094) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_119094 : ∀ T : Q, sub ratR zeroQ n119094 ≠ ratR.mul T T :=
  nonsq_of P119094 chk_119094 pos_119094 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_119094 : ∀ T : Q, sub ratR n119094 zeroQ ≠ ratR.mul T T :=
  nonsq_of P119094 chk_119094 pos_119094 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_119094 : ∀ T : Q, sub ratR (negQ n119094) zeroQ ≠ ratR.mul T T :=
  nonsq_of P119094 chk_119094 pos_119094 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr119094 : TorRel n119094 P119094 td119094 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n119094 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H119094 : Hyp n119094 P119094 td119094 :=
  ⟨chk_119094, pos_119094, tr119094, n_ne, h0n_119094, hn0_119094, hm0_119094⟩

end Tor119094

#print axioms Tor119094.negQ_n
#print axioms Tor119094.e0n
#print axioms Tor119094.e0m
#print axioms Tor119094.en0
#print axioms Tor119094.enm
#print axioms Tor119094.em0
#print axioms Tor119094.emn
#print axioms Tor119094.chk_119094
#print axioms Tor119094.pos_119094
#print axioms Tor119094.tK_ne'
#print axioms Tor119094.h0n_119094
#print axioms Tor119094.hn0_119094
#print axioms Tor119094.hm0_119094
#print axioms Tor119094.tr119094
#print axioms Tor119094.n_ne
#print axioms Tor119094.H119094
