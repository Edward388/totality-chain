/-
  bsd/Tor105735.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 105735, ps = [2, 3, 5, 7, 19, 53] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td105735, tr105735, h0n_105735, hn0_105735, hm0_105735, H105735
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor105735
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n105735 : Q := nz 105735
def tK : List Bool := [false, true, true, true, true, true]
def fK : List Bool := [true, true, true, true, true, true]
def P105735 : List Nat := [2, 3, 5, 7, 19, 53]

theorem negQ_n : negQ n105735 = normQ (-105735) 1 one_pos' := negQ_nz 105735

theorem e0n : sub ratR zeroQ n105735 = castQ (clsL true P105735 tK * (1 * 1)) := cvalI 0 105735 _ rfl
theorem e0m : sub ratR zeroQ (negQ n105735) = castQ (clsL false P105735 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-105735) _ rfl
theorem en0 : sub ratR n105735 zeroQ = castQ (clsL false P105735 tK * (1 * 1)) := cvalI 105735 0 _ rfl
theorem enm : sub ratR n105735 (negQ n105735) = castQ (clsL false P105735 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 105735 (-105735) _ rfl
theorem em0 : sub ratR (negQ n105735) zeroQ = castQ (clsL true P105735 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-105735) 0 _ rfl
theorem emn : sub ratR (negQ n105735) n105735 = castQ (clsL true P105735 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-105735) 105735 _ rfl

/-- **The torsion data of E_105735.** -/
def td105735 : TorData n105735 P105735 where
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

theorem chk_105735 : chkL P105735 = true := rfl
theorem pos_105735 : posL P105735 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P105735) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_105735 : ∀ T : Q, sub ratR zeroQ n105735 ≠ ratR.mul T T :=
  nonsq_of P105735 chk_105735 pos_105735 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_105735 : ∀ T : Q, sub ratR n105735 zeroQ ≠ ratR.mul T T :=
  nonsq_of P105735 chk_105735 pos_105735 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_105735 : ∀ T : Q, sub ratR (negQ n105735) zeroQ ≠ ratR.mul T T :=
  nonsq_of P105735 chk_105735 pos_105735 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr105735 : TorRel n105735 P105735 td105735 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n105735 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H105735 : Hyp n105735 P105735 td105735 :=
  ⟨chk_105735, pos_105735, tr105735, n_ne, h0n_105735, hn0_105735, hm0_105735⟩

end Tor105735

#print axioms Tor105735.negQ_n
#print axioms Tor105735.e0n
#print axioms Tor105735.e0m
#print axioms Tor105735.en0
#print axioms Tor105735.enm
#print axioms Tor105735.em0
#print axioms Tor105735.emn
#print axioms Tor105735.chk_105735
#print axioms Tor105735.pos_105735
#print axioms Tor105735.tK_ne'
#print axioms Tor105735.h0n_105735
#print axioms Tor105735.hn0_105735
#print axioms Tor105735.hm0_105735
#print axioms Tor105735.tr105735
#print axioms Tor105735.n_ne
#print axioms Tor105735.H105735
