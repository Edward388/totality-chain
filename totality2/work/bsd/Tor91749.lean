/-
  bsd/Tor91749.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 91749, ps = [2, 3, 7, 17, 257] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td91749, tr91749, h0n_91749, hn0_91749, hm0_91749, H91749
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor91749
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n91749 : Q := nz 91749
def tK : List Bool := [false, true, true, true, true]
def fK : List Bool := [true, true, true, true, true]
def P91749 : List Nat := [2, 3, 7, 17, 257]

theorem negQ_n : negQ n91749 = normQ (-91749) 1 one_pos' := negQ_nz 91749

theorem e0n : sub ratR zeroQ n91749 = castQ (clsL true P91749 tK * (1 * 1)) := cvalI 0 91749 _ rfl
theorem e0m : sub ratR zeroQ (negQ n91749) = castQ (clsL false P91749 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-91749) _ rfl
theorem en0 : sub ratR n91749 zeroQ = castQ (clsL false P91749 tK * (1 * 1)) := cvalI 91749 0 _ rfl
theorem enm : sub ratR n91749 (negQ n91749) = castQ (clsL false P91749 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 91749 (-91749) _ rfl
theorem em0 : sub ratR (negQ n91749) zeroQ = castQ (clsL true P91749 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-91749) 0 _ rfl
theorem emn : sub ratR (negQ n91749) n91749 = castQ (clsL true P91749 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-91749) 91749 _ rfl

/-- **The torsion data of E_91749.** -/
def td91749 : TorData n91749 P91749 where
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

theorem chk_91749 : chkL P91749 = true := rfl
theorem pos_91749 : posL P91749 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P91749) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_91749 : ∀ T : Q, sub ratR zeroQ n91749 ≠ ratR.mul T T :=
  nonsq_of P91749 chk_91749 pos_91749 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_91749 : ∀ T : Q, sub ratR n91749 zeroQ ≠ ratR.mul T T :=
  nonsq_of P91749 chk_91749 pos_91749 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_91749 : ∀ T : Q, sub ratR (negQ n91749) zeroQ ≠ ratR.mul T T :=
  nonsq_of P91749 chk_91749 pos_91749 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr91749 : TorRel n91749 P91749 td91749 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n91749 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H91749 : Hyp n91749 P91749 td91749 :=
  ⟨chk_91749, pos_91749, tr91749, n_ne, h0n_91749, hn0_91749, hm0_91749⟩

end Tor91749

#print axioms Tor91749.negQ_n
#print axioms Tor91749.e0n
#print axioms Tor91749.e0m
#print axioms Tor91749.en0
#print axioms Tor91749.enm
#print axioms Tor91749.em0
#print axioms Tor91749.emn
#print axioms Tor91749.chk_91749
#print axioms Tor91749.pos_91749
#print axioms Tor91749.tK_ne'
#print axioms Tor91749.h0n_91749
#print axioms Tor91749.hn0_91749
#print axioms Tor91749.hm0_91749
#print axioms Tor91749.tr91749
#print axioms Tor91749.n_ne
#print axioms Tor91749.H91749
