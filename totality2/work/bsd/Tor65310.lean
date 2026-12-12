/-
  bsd/Tor65310.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 65310, ps = [2, 3, 5, 7, 311] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td65310, tr65310, h0n_65310, hn0_65310, hm0_65310, H65310
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor65310
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n65310 : Q := nz 65310
def tK : List Bool := [true, true, true, true, true]
def fK : List Bool := [false, true, true, true, true]
def P65310 : List Nat := [2, 3, 5, 7, 311]

theorem negQ_n : negQ n65310 = normQ (-65310) 1 one_pos' := negQ_nz 65310

theorem e0n : sub ratR zeroQ n65310 = castQ (clsL true P65310 tK * (1 * 1)) := cvalI 0 65310 _ rfl
theorem e0m : sub ratR zeroQ (negQ n65310) = castQ (clsL false P65310 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-65310) _ rfl
theorem en0 : sub ratR n65310 zeroQ = castQ (clsL false P65310 tK * (1 * 1)) := cvalI 65310 0 _ rfl
theorem enm : sub ratR n65310 (negQ n65310) = castQ (clsL false P65310 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 65310 (-65310) _ rfl
theorem em0 : sub ratR (negQ n65310) zeroQ = castQ (clsL true P65310 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-65310) 0 _ rfl
theorem emn : sub ratR (negQ n65310) n65310 = castQ (clsL true P65310 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-65310) 65310 _ rfl

/-- **The torsion data of E_65310.** -/
def td65310 : TorData n65310 P65310 where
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

theorem chk_65310 : chkL P65310 = true := rfl
theorem pos_65310 : posL P65310 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P65310) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_65310 : ∀ T : Q, sub ratR zeroQ n65310 ≠ ratR.mul T T :=
  nonsq_of P65310 chk_65310 pos_65310 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_65310 : ∀ T : Q, sub ratR n65310 zeroQ ≠ ratR.mul T T :=
  nonsq_of P65310 chk_65310 pos_65310 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_65310 : ∀ T : Q, sub ratR (negQ n65310) zeroQ ≠ ratR.mul T T :=
  nonsq_of P65310 chk_65310 pos_65310 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr65310 : TorRel n65310 P65310 td65310 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n65310 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H65310 : Hyp n65310 P65310 td65310 :=
  ⟨chk_65310, pos_65310, tr65310, n_ne, h0n_65310, hn0_65310, hm0_65310⟩

end Tor65310

#print axioms Tor65310.negQ_n
#print axioms Tor65310.e0n
#print axioms Tor65310.e0m
#print axioms Tor65310.en0
#print axioms Tor65310.enm
#print axioms Tor65310.em0
#print axioms Tor65310.emn
#print axioms Tor65310.chk_65310
#print axioms Tor65310.pos_65310
#print axioms Tor65310.tK_ne'
#print axioms Tor65310.h0n_65310
#print axioms Tor65310.hn0_65310
#print axioms Tor65310.hm0_65310
#print axioms Tor65310.tr65310
#print axioms Tor65310.n_ne
#print axioms Tor65310.H65310
