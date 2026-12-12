/-
  bsd/Tor93126.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 93126, ps = [2, 3, 11, 17, 83] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td93126, tr93126, h0n_93126, hn0_93126, hm0_93126, H93126
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor93126
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n93126 : Q := nz 93126
def tK : List Bool := [true, true, true, true, true]
def fK : List Bool := [false, true, true, true, true]
def P93126 : List Nat := [2, 3, 11, 17, 83]

theorem negQ_n : negQ n93126 = normQ (-93126) 1 one_pos' := negQ_nz 93126

theorem e0n : sub ratR zeroQ n93126 = castQ (clsL true P93126 tK * (1 * 1)) := cvalI 0 93126 _ rfl
theorem e0m : sub ratR zeroQ (negQ n93126) = castQ (clsL false P93126 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-93126) _ rfl
theorem en0 : sub ratR n93126 zeroQ = castQ (clsL false P93126 tK * (1 * 1)) := cvalI 93126 0 _ rfl
theorem enm : sub ratR n93126 (negQ n93126) = castQ (clsL false P93126 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 93126 (-93126) _ rfl
theorem em0 : sub ratR (negQ n93126) zeroQ = castQ (clsL true P93126 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-93126) 0 _ rfl
theorem emn : sub ratR (negQ n93126) n93126 = castQ (clsL true P93126 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-93126) 93126 _ rfl

/-- **The torsion data of E_93126.** -/
def td93126 : TorData n93126 P93126 where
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

theorem chk_93126 : chkL P93126 = true := rfl
theorem pos_93126 : posL P93126 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P93126) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_93126 : ∀ T : Q, sub ratR zeroQ n93126 ≠ ratR.mul T T :=
  nonsq_of P93126 chk_93126 pos_93126 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_93126 : ∀ T : Q, sub ratR n93126 zeroQ ≠ ratR.mul T T :=
  nonsq_of P93126 chk_93126 pos_93126 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_93126 : ∀ T : Q, sub ratR (negQ n93126) zeroQ ≠ ratR.mul T T :=
  nonsq_of P93126 chk_93126 pos_93126 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr93126 : TorRel n93126 P93126 td93126 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n93126 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H93126 : Hyp n93126 P93126 td93126 :=
  ⟨chk_93126, pos_93126, tr93126, n_ne, h0n_93126, hn0_93126, hm0_93126⟩

end Tor93126

#print axioms Tor93126.negQ_n
#print axioms Tor93126.e0n
#print axioms Tor93126.e0m
#print axioms Tor93126.en0
#print axioms Tor93126.enm
#print axioms Tor93126.em0
#print axioms Tor93126.emn
#print axioms Tor93126.chk_93126
#print axioms Tor93126.pos_93126
#print axioms Tor93126.tK_ne'
#print axioms Tor93126.h0n_93126
#print axioms Tor93126.hn0_93126
#print axioms Tor93126.hm0_93126
#print axioms Tor93126.tr93126
#print axioms Tor93126.n_ne
#print axioms Tor93126.H93126
