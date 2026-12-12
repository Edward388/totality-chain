/-
  bsd/Tor40406.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 40406, ps = [2, 89, 227] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td40406, tr40406, h0n_40406, hn0_40406, hm0_40406, H40406
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor40406
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n40406 : Q := nz 40406
def tK : List Bool := [true, true, true]
def fK : List Bool := [false, true, true]
def P40406 : List Nat := [2, 89, 227]

theorem negQ_n : negQ n40406 = normQ (-40406) 1 one_pos' := negQ_nz 40406

theorem e0n : sub ratR zeroQ n40406 = castQ (clsL true P40406 tK * (1 * 1)) := cvalI 0 40406 _ rfl
theorem e0m : sub ratR zeroQ (negQ n40406) = castQ (clsL false P40406 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-40406) _ rfl
theorem en0 : sub ratR n40406 zeroQ = castQ (clsL false P40406 tK * (1 * 1)) := cvalI 40406 0 _ rfl
theorem enm : sub ratR n40406 (negQ n40406) = castQ (clsL false P40406 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 40406 (-40406) _ rfl
theorem em0 : sub ratR (negQ n40406) zeroQ = castQ (clsL true P40406 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-40406) 0 _ rfl
theorem emn : sub ratR (negQ n40406) n40406 = castQ (clsL true P40406 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-40406) 40406 _ rfl

/-- **The torsion data of E_40406.** -/
def td40406 : TorData n40406 P40406 where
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

theorem chk_40406 : chkL P40406 = true := rfl
theorem pos_40406 : posL P40406 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P40406) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_40406 : ∀ T : Q, sub ratR zeroQ n40406 ≠ ratR.mul T T :=
  nonsq_of P40406 chk_40406 pos_40406 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_40406 : ∀ T : Q, sub ratR n40406 zeroQ ≠ ratR.mul T T :=
  nonsq_of P40406 chk_40406 pos_40406 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_40406 : ∀ T : Q, sub ratR (negQ n40406) zeroQ ≠ ratR.mul T T :=
  nonsq_of P40406 chk_40406 pos_40406 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr40406 : TorRel n40406 P40406 td40406 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n40406 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H40406 : Hyp n40406 P40406 td40406 :=
  ⟨chk_40406, pos_40406, tr40406, n_ne, h0n_40406, hn0_40406, hm0_40406⟩

end Tor40406

#print axioms Tor40406.negQ_n
#print axioms Tor40406.e0n
#print axioms Tor40406.e0m
#print axioms Tor40406.en0
#print axioms Tor40406.enm
#print axioms Tor40406.em0
#print axioms Tor40406.emn
#print axioms Tor40406.chk_40406
#print axioms Tor40406.pos_40406
#print axioms Tor40406.tK_ne'
#print axioms Tor40406.h0n_40406
#print axioms Tor40406.hn0_40406
#print axioms Tor40406.hm0_40406
#print axioms Tor40406.tr40406
#print axioms Tor40406.n_ne
#print axioms Tor40406.H40406
