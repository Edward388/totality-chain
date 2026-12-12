/-
  bsd/Tor7766.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 7766, ps = [2, 11, 353] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td7766, tr7766, h0n_7766, hn0_7766, hm0_7766, H7766
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor7766
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n7766 : Q := nz 7766
def tK : List Bool := [true, true, true]
def fK : List Bool := [false, true, true]
def P7766 : List Nat := [2, 11, 353]

theorem negQ_n : negQ n7766 = normQ (-7766) 1 one_pos' := negQ_nz 7766

theorem e0n : sub ratR zeroQ n7766 = castQ (clsL true P7766 tK * (1 * 1)) := cvalI 0 7766 _ rfl
theorem e0m : sub ratR zeroQ (negQ n7766) = castQ (clsL false P7766 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-7766) _ rfl
theorem en0 : sub ratR n7766 zeroQ = castQ (clsL false P7766 tK * (1 * 1)) := cvalI 7766 0 _ rfl
theorem enm : sub ratR n7766 (negQ n7766) = castQ (clsL false P7766 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 7766 (-7766) _ rfl
theorem em0 : sub ratR (negQ n7766) zeroQ = castQ (clsL true P7766 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-7766) 0 _ rfl
theorem emn : sub ratR (negQ n7766) n7766 = castQ (clsL true P7766 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-7766) 7766 _ rfl

/-- **The torsion data of E_7766.** -/
def td7766 : TorData n7766 P7766 where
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

theorem chk_7766 : chkL P7766 = true := rfl
theorem pos_7766 : posL P7766 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P7766) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_7766 : ∀ T : Q, sub ratR zeroQ n7766 ≠ ratR.mul T T :=
  nonsq_of P7766 chk_7766 pos_7766 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_7766 : ∀ T : Q, sub ratR n7766 zeroQ ≠ ratR.mul T T :=
  nonsq_of P7766 chk_7766 pos_7766 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_7766 : ∀ T : Q, sub ratR (negQ n7766) zeroQ ≠ ratR.mul T T :=
  nonsq_of P7766 chk_7766 pos_7766 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr7766 : TorRel n7766 P7766 td7766 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n7766 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H7766 : Hyp n7766 P7766 td7766 :=
  ⟨chk_7766, pos_7766, tr7766, n_ne, h0n_7766, hn0_7766, hm0_7766⟩

end Tor7766

#print axioms Tor7766.negQ_n
#print axioms Tor7766.e0n
#print axioms Tor7766.e0m
#print axioms Tor7766.en0
#print axioms Tor7766.enm
#print axioms Tor7766.em0
#print axioms Tor7766.emn
#print axioms Tor7766.chk_7766
#print axioms Tor7766.pos_7766
#print axioms Tor7766.tK_ne'
#print axioms Tor7766.h0n_7766
#print axioms Tor7766.hn0_7766
#print axioms Tor7766.hm0_7766
#print axioms Tor7766.tr7766
#print axioms Tor7766.n_ne
#print axioms Tor7766.H7766
