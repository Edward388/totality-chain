/-
  bsd/Tor40397.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 40397, ps = [2, 7, 29, 199] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td40397, tr40397, h0n_40397, hn0_40397, hm0_40397, H40397
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor40397
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n40397 : Q := nz 40397
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P40397 : List Nat := [2, 7, 29, 199]

theorem negQ_n : negQ n40397 = normQ (-40397) 1 one_pos' := negQ_nz 40397

theorem e0n : sub ratR zeroQ n40397 = castQ (clsL true P40397 tK * (1 * 1)) := cvalI 0 40397 _ rfl
theorem e0m : sub ratR zeroQ (negQ n40397) = castQ (clsL false P40397 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-40397) _ rfl
theorem en0 : sub ratR n40397 zeroQ = castQ (clsL false P40397 tK * (1 * 1)) := cvalI 40397 0 _ rfl
theorem enm : sub ratR n40397 (negQ n40397) = castQ (clsL false P40397 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 40397 (-40397) _ rfl
theorem em0 : sub ratR (negQ n40397) zeroQ = castQ (clsL true P40397 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-40397) 0 _ rfl
theorem emn : sub ratR (negQ n40397) n40397 = castQ (clsL true P40397 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-40397) 40397 _ rfl

/-- **The torsion data of E_40397.** -/
def td40397 : TorData n40397 P40397 where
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

theorem chk_40397 : chkL P40397 = true := rfl
theorem pos_40397 : posL P40397 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P40397) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_40397 : ∀ T : Q, sub ratR zeroQ n40397 ≠ ratR.mul T T :=
  nonsq_of P40397 chk_40397 pos_40397 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_40397 : ∀ T : Q, sub ratR n40397 zeroQ ≠ ratR.mul T T :=
  nonsq_of P40397 chk_40397 pos_40397 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_40397 : ∀ T : Q, sub ratR (negQ n40397) zeroQ ≠ ratR.mul T T :=
  nonsq_of P40397 chk_40397 pos_40397 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr40397 : TorRel n40397 P40397 td40397 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n40397 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H40397 : Hyp n40397 P40397 td40397 :=
  ⟨chk_40397, pos_40397, tr40397, n_ne, h0n_40397, hn0_40397, hm0_40397⟩

end Tor40397

#print axioms Tor40397.negQ_n
#print axioms Tor40397.e0n
#print axioms Tor40397.e0m
#print axioms Tor40397.en0
#print axioms Tor40397.enm
#print axioms Tor40397.em0
#print axioms Tor40397.emn
#print axioms Tor40397.chk_40397
#print axioms Tor40397.pos_40397
#print axioms Tor40397.tK_ne'
#print axioms Tor40397.h0n_40397
#print axioms Tor40397.hn0_40397
#print axioms Tor40397.hm0_40397
#print axioms Tor40397.tr40397
#print axioms Tor40397.n_ne
#print axioms Tor40397.H40397
