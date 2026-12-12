/-
  bsd/Tor75174.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 75174, ps = [2, 3, 11, 17, 67] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td75174, tr75174, h0n_75174, hn0_75174, hm0_75174, H75174
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor75174
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n75174 : Q := nz 75174
def tK : List Bool := [true, true, true, true, true]
def fK : List Bool := [false, true, true, true, true]
def P75174 : List Nat := [2, 3, 11, 17, 67]

theorem negQ_n : negQ n75174 = normQ (-75174) 1 one_pos' := negQ_nz 75174

theorem e0n : sub ratR zeroQ n75174 = castQ (clsL true P75174 tK * (1 * 1)) := cvalI 0 75174 _ rfl
theorem e0m : sub ratR zeroQ (negQ n75174) = castQ (clsL false P75174 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-75174) _ rfl
theorem en0 : sub ratR n75174 zeroQ = castQ (clsL false P75174 tK * (1 * 1)) := cvalI 75174 0 _ rfl
theorem enm : sub ratR n75174 (negQ n75174) = castQ (clsL false P75174 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 75174 (-75174) _ rfl
theorem em0 : sub ratR (negQ n75174) zeroQ = castQ (clsL true P75174 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-75174) 0 _ rfl
theorem emn : sub ratR (negQ n75174) n75174 = castQ (clsL true P75174 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-75174) 75174 _ rfl

/-- **The torsion data of E_75174.** -/
def td75174 : TorData n75174 P75174 where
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

theorem chk_75174 : chkL P75174 = true := rfl
theorem pos_75174 : posL P75174 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P75174) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_75174 : ∀ T : Q, sub ratR zeroQ n75174 ≠ ratR.mul T T :=
  nonsq_of P75174 chk_75174 pos_75174 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_75174 : ∀ T : Q, sub ratR n75174 zeroQ ≠ ratR.mul T T :=
  nonsq_of P75174 chk_75174 pos_75174 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_75174 : ∀ T : Q, sub ratR (negQ n75174) zeroQ ≠ ratR.mul T T :=
  nonsq_of P75174 chk_75174 pos_75174 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr75174 : TorRel n75174 P75174 td75174 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n75174 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H75174 : Hyp n75174 P75174 td75174 :=
  ⟨chk_75174, pos_75174, tr75174, n_ne, h0n_75174, hn0_75174, hm0_75174⟩

end Tor75174

#print axioms Tor75174.negQ_n
#print axioms Tor75174.e0n
#print axioms Tor75174.e0m
#print axioms Tor75174.en0
#print axioms Tor75174.enm
#print axioms Tor75174.em0
#print axioms Tor75174.emn
#print axioms Tor75174.chk_75174
#print axioms Tor75174.pos_75174
#print axioms Tor75174.tK_ne'
#print axioms Tor75174.h0n_75174
#print axioms Tor75174.hn0_75174
#print axioms Tor75174.hm0_75174
#print axioms Tor75174.tr75174
#print axioms Tor75174.n_ne
#print axioms Tor75174.H75174
