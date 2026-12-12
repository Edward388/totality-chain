/-
  bsd/Tor60006.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 60006, ps = [2, 3, 73, 137] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td60006, tr60006, h0n_60006, hn0_60006, hm0_60006, H60006
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor60006
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n60006 : Q := nz 60006
def tK : List Bool := [true, true, true, true]
def fK : List Bool := [false, true, true, true]
def P60006 : List Nat := [2, 3, 73, 137]

theorem negQ_n : negQ n60006 = normQ (-60006) 1 one_pos' := negQ_nz 60006

theorem e0n : sub ratR zeroQ n60006 = castQ (clsL true P60006 tK * (1 * 1)) := cvalI 0 60006 _ rfl
theorem e0m : sub ratR zeroQ (negQ n60006) = castQ (clsL false P60006 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-60006) _ rfl
theorem en0 : sub ratR n60006 zeroQ = castQ (clsL false P60006 tK * (1 * 1)) := cvalI 60006 0 _ rfl
theorem enm : sub ratR n60006 (negQ n60006) = castQ (clsL false P60006 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 60006 (-60006) _ rfl
theorem em0 : sub ratR (negQ n60006) zeroQ = castQ (clsL true P60006 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-60006) 0 _ rfl
theorem emn : sub ratR (negQ n60006) n60006 = castQ (clsL true P60006 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-60006) 60006 _ rfl

/-- **The torsion data of E_60006.** -/
def td60006 : TorData n60006 P60006 where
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

theorem chk_60006 : chkL P60006 = true := rfl
theorem pos_60006 : posL P60006 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P60006) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_60006 : ∀ T : Q, sub ratR zeroQ n60006 ≠ ratR.mul T T :=
  nonsq_of P60006 chk_60006 pos_60006 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_60006 : ∀ T : Q, sub ratR n60006 zeroQ ≠ ratR.mul T T :=
  nonsq_of P60006 chk_60006 pos_60006 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_60006 : ∀ T : Q, sub ratR (negQ n60006) zeroQ ≠ ratR.mul T T :=
  nonsq_of P60006 chk_60006 pos_60006 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr60006 : TorRel n60006 P60006 td60006 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n60006 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H60006 : Hyp n60006 P60006 td60006 :=
  ⟨chk_60006, pos_60006, tr60006, n_ne, h0n_60006, hn0_60006, hm0_60006⟩

end Tor60006

#print axioms Tor60006.negQ_n
#print axioms Tor60006.e0n
#print axioms Tor60006.e0m
#print axioms Tor60006.en0
#print axioms Tor60006.enm
#print axioms Tor60006.em0
#print axioms Tor60006.emn
#print axioms Tor60006.chk_60006
#print axioms Tor60006.pos_60006
#print axioms Tor60006.tK_ne'
#print axioms Tor60006.h0n_60006
#print axioms Tor60006.hn0_60006
#print axioms Tor60006.hm0_60006
#print axioms Tor60006.tr60006
#print axioms Tor60006.n_ne
#print axioms Tor60006.H60006
