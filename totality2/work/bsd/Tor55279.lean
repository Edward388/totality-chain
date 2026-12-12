/-
  bsd/Tor55279.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 55279, ps = [2, 7, 53, 149] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td55279, tr55279, h0n_55279, hn0_55279, hm0_55279, H55279
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor55279
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n55279 : Q := nz 55279
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P55279 : List Nat := [2, 7, 53, 149]

theorem negQ_n : negQ n55279 = normQ (-55279) 1 one_pos' := negQ_nz 55279

theorem e0n : sub ratR zeroQ n55279 = castQ (clsL true P55279 tK * (1 * 1)) := cvalI 0 55279 _ rfl
theorem e0m : sub ratR zeroQ (negQ n55279) = castQ (clsL false P55279 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-55279) _ rfl
theorem en0 : sub ratR n55279 zeroQ = castQ (clsL false P55279 tK * (1 * 1)) := cvalI 55279 0 _ rfl
theorem enm : sub ratR n55279 (negQ n55279) = castQ (clsL false P55279 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 55279 (-55279) _ rfl
theorem em0 : sub ratR (negQ n55279) zeroQ = castQ (clsL true P55279 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-55279) 0 _ rfl
theorem emn : sub ratR (negQ n55279) n55279 = castQ (clsL true P55279 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-55279) 55279 _ rfl

/-- **The torsion data of E_55279.** -/
def td55279 : TorData n55279 P55279 where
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

theorem chk_55279 : chkL P55279 = true := rfl
theorem pos_55279 : posL P55279 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P55279) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_55279 : ∀ T : Q, sub ratR zeroQ n55279 ≠ ratR.mul T T :=
  nonsq_of P55279 chk_55279 pos_55279 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_55279 : ∀ T : Q, sub ratR n55279 zeroQ ≠ ratR.mul T T :=
  nonsq_of P55279 chk_55279 pos_55279 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_55279 : ∀ T : Q, sub ratR (negQ n55279) zeroQ ≠ ratR.mul T T :=
  nonsq_of P55279 chk_55279 pos_55279 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr55279 : TorRel n55279 P55279 td55279 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n55279 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H55279 : Hyp n55279 P55279 td55279 :=
  ⟨chk_55279, pos_55279, tr55279, n_ne, h0n_55279, hn0_55279, hm0_55279⟩

end Tor55279

#print axioms Tor55279.negQ_n
#print axioms Tor55279.e0n
#print axioms Tor55279.e0m
#print axioms Tor55279.en0
#print axioms Tor55279.enm
#print axioms Tor55279.em0
#print axioms Tor55279.emn
#print axioms Tor55279.chk_55279
#print axioms Tor55279.pos_55279
#print axioms Tor55279.tK_ne'
#print axioms Tor55279.h0n_55279
#print axioms Tor55279.hn0_55279
#print axioms Tor55279.hm0_55279
#print axioms Tor55279.tr55279
#print axioms Tor55279.n_ne
#print axioms Tor55279.H55279
