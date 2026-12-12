/-
  bsd/Tor51590.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 51590, ps = [2, 5, 7, 11, 67] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td51590, tr51590, h0n_51590, hn0_51590, hm0_51590, H51590
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor51590
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n51590 : Q := nz 51590
def tK : List Bool := [true, true, true, true, true]
def fK : List Bool := [false, true, true, true, true]
def P51590 : List Nat := [2, 5, 7, 11, 67]

theorem negQ_n : negQ n51590 = normQ (-51590) 1 one_pos' := negQ_nz 51590

theorem e0n : sub ratR zeroQ n51590 = castQ (clsL true P51590 tK * (1 * 1)) := cvalI 0 51590 _ rfl
theorem e0m : sub ratR zeroQ (negQ n51590) = castQ (clsL false P51590 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-51590) _ rfl
theorem en0 : sub ratR n51590 zeroQ = castQ (clsL false P51590 tK * (1 * 1)) := cvalI 51590 0 _ rfl
theorem enm : sub ratR n51590 (negQ n51590) = castQ (clsL false P51590 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 51590 (-51590) _ rfl
theorem em0 : sub ratR (negQ n51590) zeroQ = castQ (clsL true P51590 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-51590) 0 _ rfl
theorem emn : sub ratR (negQ n51590) n51590 = castQ (clsL true P51590 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-51590) 51590 _ rfl

/-- **The torsion data of E_51590.** -/
def td51590 : TorData n51590 P51590 where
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

theorem chk_51590 : chkL P51590 = true := rfl
theorem pos_51590 : posL P51590 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P51590) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_51590 : ∀ T : Q, sub ratR zeroQ n51590 ≠ ratR.mul T T :=
  nonsq_of P51590 chk_51590 pos_51590 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_51590 : ∀ T : Q, sub ratR n51590 zeroQ ≠ ratR.mul T T :=
  nonsq_of P51590 chk_51590 pos_51590 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_51590 : ∀ T : Q, sub ratR (negQ n51590) zeroQ ≠ ratR.mul T T :=
  nonsq_of P51590 chk_51590 pos_51590 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr51590 : TorRel n51590 P51590 td51590 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n51590 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H51590 : Hyp n51590 P51590 td51590 :=
  ⟨chk_51590, pos_51590, tr51590, n_ne, h0n_51590, hn0_51590, hm0_51590⟩

end Tor51590

#print axioms Tor51590.negQ_n
#print axioms Tor51590.e0n
#print axioms Tor51590.e0m
#print axioms Tor51590.en0
#print axioms Tor51590.enm
#print axioms Tor51590.em0
#print axioms Tor51590.emn
#print axioms Tor51590.chk_51590
#print axioms Tor51590.pos_51590
#print axioms Tor51590.tK_ne'
#print axioms Tor51590.h0n_51590
#print axioms Tor51590.hn0_51590
#print axioms Tor51590.hm0_51590
#print axioms Tor51590.tr51590
#print axioms Tor51590.n_ne
#print axioms Tor51590.H51590
