/-
  bsd/Tor40885.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 40885, ps = [2, 5, 13, 17, 37] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td40885, tr40885, h0n_40885, hn0_40885, hm0_40885, H40885
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor40885
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n40885 : Q := nz 40885
def tK : List Bool := [false, true, true, true, true]
def fK : List Bool := [true, true, true, true, true]
def P40885 : List Nat := [2, 5, 13, 17, 37]

theorem negQ_n : negQ n40885 = normQ (-40885) 1 one_pos' := negQ_nz 40885

theorem e0n : sub ratR zeroQ n40885 = castQ (clsL true P40885 tK * (1 * 1)) := cvalI 0 40885 _ rfl
theorem e0m : sub ratR zeroQ (negQ n40885) = castQ (clsL false P40885 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-40885) _ rfl
theorem en0 : sub ratR n40885 zeroQ = castQ (clsL false P40885 tK * (1 * 1)) := cvalI 40885 0 _ rfl
theorem enm : sub ratR n40885 (negQ n40885) = castQ (clsL false P40885 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 40885 (-40885) _ rfl
theorem em0 : sub ratR (negQ n40885) zeroQ = castQ (clsL true P40885 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-40885) 0 _ rfl
theorem emn : sub ratR (negQ n40885) n40885 = castQ (clsL true P40885 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-40885) 40885 _ rfl

/-- **The torsion data of E_40885.** -/
def td40885 : TorData n40885 P40885 where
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

theorem chk_40885 : chkL P40885 = true := rfl
theorem pos_40885 : posL P40885 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P40885) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_40885 : ∀ T : Q, sub ratR zeroQ n40885 ≠ ratR.mul T T :=
  nonsq_of P40885 chk_40885 pos_40885 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_40885 : ∀ T : Q, sub ratR n40885 zeroQ ≠ ratR.mul T T :=
  nonsq_of P40885 chk_40885 pos_40885 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_40885 : ∀ T : Q, sub ratR (negQ n40885) zeroQ ≠ ratR.mul T T :=
  nonsq_of P40885 chk_40885 pos_40885 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr40885 : TorRel n40885 P40885 td40885 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n40885 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H40885 : Hyp n40885 P40885 td40885 :=
  ⟨chk_40885, pos_40885, tr40885, n_ne, h0n_40885, hn0_40885, hm0_40885⟩

end Tor40885

#print axioms Tor40885.negQ_n
#print axioms Tor40885.e0n
#print axioms Tor40885.e0m
#print axioms Tor40885.en0
#print axioms Tor40885.enm
#print axioms Tor40885.em0
#print axioms Tor40885.emn
#print axioms Tor40885.chk_40885
#print axioms Tor40885.pos_40885
#print axioms Tor40885.tK_ne'
#print axioms Tor40885.h0n_40885
#print axioms Tor40885.hn0_40885
#print axioms Tor40885.hm0_40885
#print axioms Tor40885.tr40885
#print axioms Tor40885.n_ne
#print axioms Tor40885.H40885
