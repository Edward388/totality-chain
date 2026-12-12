/-
  bsd/Tor123510.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 123510, ps = [2, 3, 5, 23, 179] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td123510, tr123510, h0n_123510, hn0_123510, hm0_123510, H123510
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor123510
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n123510 : Q := nz 123510
def tK : List Bool := [true, true, true, true, true]
def fK : List Bool := [false, true, true, true, true]
def P123510 : List Nat := [2, 3, 5, 23, 179]

theorem negQ_n : negQ n123510 = normQ (-123510) 1 one_pos' := negQ_nz 123510

theorem e0n : sub ratR zeroQ n123510 = castQ (clsL true P123510 tK * (1 * 1)) := cvalI 0 123510 _ rfl
theorem e0m : sub ratR zeroQ (negQ n123510) = castQ (clsL false P123510 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-123510) _ rfl
theorem en0 : sub ratR n123510 zeroQ = castQ (clsL false P123510 tK * (1 * 1)) := cvalI 123510 0 _ rfl
theorem enm : sub ratR n123510 (negQ n123510) = castQ (clsL false P123510 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 123510 (-123510) _ rfl
theorem em0 : sub ratR (negQ n123510) zeroQ = castQ (clsL true P123510 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-123510) 0 _ rfl
theorem emn : sub ratR (negQ n123510) n123510 = castQ (clsL true P123510 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-123510) 123510 _ rfl

/-- **The torsion data of E_123510.** -/
def td123510 : TorData n123510 P123510 where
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

theorem chk_123510 : chkL P123510 = true := rfl
theorem pos_123510 : posL P123510 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P123510) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_123510 : ∀ T : Q, sub ratR zeroQ n123510 ≠ ratR.mul T T :=
  nonsq_of P123510 chk_123510 pos_123510 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_123510 : ∀ T : Q, sub ratR n123510 zeroQ ≠ ratR.mul T T :=
  nonsq_of P123510 chk_123510 pos_123510 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_123510 : ∀ T : Q, sub ratR (negQ n123510) zeroQ ≠ ratR.mul T T :=
  nonsq_of P123510 chk_123510 pos_123510 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr123510 : TorRel n123510 P123510 td123510 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n123510 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H123510 : Hyp n123510 P123510 td123510 :=
  ⟨chk_123510, pos_123510, tr123510, n_ne, h0n_123510, hn0_123510, hm0_123510⟩

end Tor123510

#print axioms Tor123510.negQ_n
#print axioms Tor123510.e0n
#print axioms Tor123510.e0m
#print axioms Tor123510.en0
#print axioms Tor123510.enm
#print axioms Tor123510.em0
#print axioms Tor123510.emn
#print axioms Tor123510.chk_123510
#print axioms Tor123510.pos_123510
#print axioms Tor123510.tK_ne'
#print axioms Tor123510.h0n_123510
#print axioms Tor123510.hn0_123510
#print axioms Tor123510.hm0_123510
#print axioms Tor123510.tr123510
#print axioms Tor123510.n_ne
#print axioms Tor123510.H123510
