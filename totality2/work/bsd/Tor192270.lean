/-
  bsd/Tor192270.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 192270, ps = [2, 3, 5, 13, 17, 29] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td192270, tr192270, h0n_192270, hn0_192270, hm0_192270, H192270
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor192270
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n192270 : Q := nz 192270
def tK : List Bool := [true, true, true, true, true, true]
def fK : List Bool := [false, true, true, true, true, true]
def P192270 : List Nat := [2, 3, 5, 13, 17, 29]

theorem negQ_n : negQ n192270 = normQ (-192270) 1 one_pos' := negQ_nz 192270

theorem e0n : sub ratR zeroQ n192270 = castQ (clsL true P192270 tK * (1 * 1)) := cvalI 0 192270 _ rfl
theorem e0m : sub ratR zeroQ (negQ n192270) = castQ (clsL false P192270 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-192270) _ rfl
theorem en0 : sub ratR n192270 zeroQ = castQ (clsL false P192270 tK * (1 * 1)) := cvalI 192270 0 _ rfl
theorem enm : sub ratR n192270 (negQ n192270) = castQ (clsL false P192270 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 192270 (-192270) _ rfl
theorem em0 : sub ratR (negQ n192270) zeroQ = castQ (clsL true P192270 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-192270) 0 _ rfl
theorem emn : sub ratR (negQ n192270) n192270 = castQ (clsL true P192270 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-192270) 192270 _ rfl

/-- **The torsion data of E_192270.** -/
def td192270 : TorData n192270 P192270 where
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

theorem chk_192270 : chkL P192270 = true := rfl
theorem pos_192270 : posL P192270 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P192270) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_192270 : ∀ T : Q, sub ratR zeroQ n192270 ≠ ratR.mul T T :=
  nonsq_of P192270 chk_192270 pos_192270 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_192270 : ∀ T : Q, sub ratR n192270 zeroQ ≠ ratR.mul T T :=
  nonsq_of P192270 chk_192270 pos_192270 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_192270 : ∀ T : Q, sub ratR (negQ n192270) zeroQ ≠ ratR.mul T T :=
  nonsq_of P192270 chk_192270 pos_192270 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr192270 : TorRel n192270 P192270 td192270 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n192270 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H192270 : Hyp n192270 P192270 td192270 :=
  ⟨chk_192270, pos_192270, tr192270, n_ne, h0n_192270, hn0_192270, hm0_192270⟩

end Tor192270

#print axioms Tor192270.negQ_n
#print axioms Tor192270.e0n
#print axioms Tor192270.e0m
#print axioms Tor192270.en0
#print axioms Tor192270.enm
#print axioms Tor192270.em0
#print axioms Tor192270.emn
#print axioms Tor192270.chk_192270
#print axioms Tor192270.pos_192270
#print axioms Tor192270.tK_ne'
#print axioms Tor192270.h0n_192270
#print axioms Tor192270.hn0_192270
#print axioms Tor192270.hm0_192270
#print axioms Tor192270.tr192270
#print axioms Tor192270.n_ne
#print axioms Tor192270.H192270
