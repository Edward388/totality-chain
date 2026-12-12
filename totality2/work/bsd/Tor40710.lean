/-
  bsd/Tor40710.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 40710, ps = [2, 3, 5, 23, 59] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td40710, tr40710, h0n_40710, hn0_40710, hm0_40710, H40710
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor40710
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n40710 : Q := nz 40710
def tK : List Bool := [true, true, true, true, true]
def fK : List Bool := [false, true, true, true, true]
def P40710 : List Nat := [2, 3, 5, 23, 59]

theorem negQ_n : negQ n40710 = normQ (-40710) 1 one_pos' := negQ_nz 40710

theorem e0n : sub ratR zeroQ n40710 = castQ (clsL true P40710 tK * (1 * 1)) := cvalI 0 40710 _ rfl
theorem e0m : sub ratR zeroQ (negQ n40710) = castQ (clsL false P40710 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-40710) _ rfl
theorem en0 : sub ratR n40710 zeroQ = castQ (clsL false P40710 tK * (1 * 1)) := cvalI 40710 0 _ rfl
theorem enm : sub ratR n40710 (negQ n40710) = castQ (clsL false P40710 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 40710 (-40710) _ rfl
theorem em0 : sub ratR (negQ n40710) zeroQ = castQ (clsL true P40710 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-40710) 0 _ rfl
theorem emn : sub ratR (negQ n40710) n40710 = castQ (clsL true P40710 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-40710) 40710 _ rfl

/-- **The torsion data of E_40710.** -/
def td40710 : TorData n40710 P40710 where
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

theorem chk_40710 : chkL P40710 = true := rfl
theorem pos_40710 : posL P40710 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P40710) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_40710 : ∀ T : Q, sub ratR zeroQ n40710 ≠ ratR.mul T T :=
  nonsq_of P40710 chk_40710 pos_40710 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_40710 : ∀ T : Q, sub ratR n40710 zeroQ ≠ ratR.mul T T :=
  nonsq_of P40710 chk_40710 pos_40710 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_40710 : ∀ T : Q, sub ratR (negQ n40710) zeroQ ≠ ratR.mul T T :=
  nonsq_of P40710 chk_40710 pos_40710 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr40710 : TorRel n40710 P40710 td40710 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n40710 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H40710 : Hyp n40710 P40710 td40710 :=
  ⟨chk_40710, pos_40710, tr40710, n_ne, h0n_40710, hn0_40710, hm0_40710⟩

end Tor40710

#print axioms Tor40710.negQ_n
#print axioms Tor40710.e0n
#print axioms Tor40710.e0m
#print axioms Tor40710.en0
#print axioms Tor40710.enm
#print axioms Tor40710.em0
#print axioms Tor40710.emn
#print axioms Tor40710.chk_40710
#print axioms Tor40710.pos_40710
#print axioms Tor40710.tK_ne'
#print axioms Tor40710.h0n_40710
#print axioms Tor40710.hn0_40710
#print axioms Tor40710.hm0_40710
#print axioms Tor40710.tr40710
#print axioms Tor40710.n_ne
#print axioms Tor40710.H40710
