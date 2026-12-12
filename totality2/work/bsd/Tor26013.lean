/-
  bsd/Tor26013.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 26013, ps = [2, 3, 13, 23, 29] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td26013, tr26013, h0n_26013, hn0_26013, hm0_26013, H26013
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor26013
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n26013 : Q := nz 26013
def tK : List Bool := [false, true, true, true, true]
def fK : List Bool := [true, true, true, true, true]
def P26013 : List Nat := [2, 3, 13, 23, 29]

theorem negQ_n : negQ n26013 = normQ (-26013) 1 one_pos' := negQ_nz 26013

theorem e0n : sub ratR zeroQ n26013 = castQ (clsL true P26013 tK * (1 * 1)) := cvalI 0 26013 _ rfl
theorem e0m : sub ratR zeroQ (negQ n26013) = castQ (clsL false P26013 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-26013) _ rfl
theorem en0 : sub ratR n26013 zeroQ = castQ (clsL false P26013 tK * (1 * 1)) := cvalI 26013 0 _ rfl
theorem enm : sub ratR n26013 (negQ n26013) = castQ (clsL false P26013 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 26013 (-26013) _ rfl
theorem em0 : sub ratR (negQ n26013) zeroQ = castQ (clsL true P26013 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-26013) 0 _ rfl
theorem emn : sub ratR (negQ n26013) n26013 = castQ (clsL true P26013 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-26013) 26013 _ rfl

/-- **The torsion data of E_26013.** -/
def td26013 : TorData n26013 P26013 where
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

theorem chk_26013 : chkL P26013 = true := rfl
theorem pos_26013 : posL P26013 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P26013) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_26013 : ∀ T : Q, sub ratR zeroQ n26013 ≠ ratR.mul T T :=
  nonsq_of P26013 chk_26013 pos_26013 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_26013 : ∀ T : Q, sub ratR n26013 zeroQ ≠ ratR.mul T T :=
  nonsq_of P26013 chk_26013 pos_26013 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_26013 : ∀ T : Q, sub ratR (negQ n26013) zeroQ ≠ ratR.mul T T :=
  nonsq_of P26013 chk_26013 pos_26013 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr26013 : TorRel n26013 P26013 td26013 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n26013 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H26013 : Hyp n26013 P26013 td26013 :=
  ⟨chk_26013, pos_26013, tr26013, n_ne, h0n_26013, hn0_26013, hm0_26013⟩

end Tor26013

#print axioms Tor26013.negQ_n
#print axioms Tor26013.e0n
#print axioms Tor26013.e0m
#print axioms Tor26013.en0
#print axioms Tor26013.enm
#print axioms Tor26013.em0
#print axioms Tor26013.emn
#print axioms Tor26013.chk_26013
#print axioms Tor26013.pos_26013
#print axioms Tor26013.tK_ne'
#print axioms Tor26013.h0n_26013
#print axioms Tor26013.hn0_26013
#print axioms Tor26013.hm0_26013
#print axioms Tor26013.tr26013
#print axioms Tor26013.n_ne
#print axioms Tor26013.H26013
