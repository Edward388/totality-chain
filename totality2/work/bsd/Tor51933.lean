/-
  bsd/Tor51933.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 51933, ps = [2, 3, 7, 2473] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td51933, tr51933, h0n_51933, hn0_51933, hm0_51933, H51933
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor51933
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n51933 : Q := nz 51933
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P51933 : List Nat := [2, 3, 7, 2473]

theorem negQ_n : negQ n51933 = normQ (-51933) 1 one_pos' := negQ_nz 51933

theorem e0n : sub ratR zeroQ n51933 = castQ (clsL true P51933 tK * (1 * 1)) := cvalI 0 51933 _ rfl
theorem e0m : sub ratR zeroQ (negQ n51933) = castQ (clsL false P51933 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-51933) _ rfl
theorem en0 : sub ratR n51933 zeroQ = castQ (clsL false P51933 tK * (1 * 1)) := cvalI 51933 0 _ rfl
theorem enm : sub ratR n51933 (negQ n51933) = castQ (clsL false P51933 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 51933 (-51933) _ rfl
theorem em0 : sub ratR (negQ n51933) zeroQ = castQ (clsL true P51933 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-51933) 0 _ rfl
theorem emn : sub ratR (negQ n51933) n51933 = castQ (clsL true P51933 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-51933) 51933 _ rfl

/-- **The torsion data of E_51933.** -/
def td51933 : TorData n51933 P51933 where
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

theorem chk_51933 : chkL P51933 = true := rfl
theorem pos_51933 : posL P51933 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P51933) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_51933 : ∀ T : Q, sub ratR zeroQ n51933 ≠ ratR.mul T T :=
  nonsq_of P51933 chk_51933 pos_51933 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_51933 : ∀ T : Q, sub ratR n51933 zeroQ ≠ ratR.mul T T :=
  nonsq_of P51933 chk_51933 pos_51933 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_51933 : ∀ T : Q, sub ratR (negQ n51933) zeroQ ≠ ratR.mul T T :=
  nonsq_of P51933 chk_51933 pos_51933 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr51933 : TorRel n51933 P51933 td51933 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n51933 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H51933 : Hyp n51933 P51933 td51933 :=
  ⟨chk_51933, pos_51933, tr51933, n_ne, h0n_51933, hn0_51933, hm0_51933⟩

end Tor51933

#print axioms Tor51933.negQ_n
#print axioms Tor51933.e0n
#print axioms Tor51933.e0m
#print axioms Tor51933.en0
#print axioms Tor51933.enm
#print axioms Tor51933.em0
#print axioms Tor51933.emn
#print axioms Tor51933.chk_51933
#print axioms Tor51933.pos_51933
#print axioms Tor51933.tK_ne'
#print axioms Tor51933.h0n_51933
#print axioms Tor51933.hn0_51933
#print axioms Tor51933.hm0_51933
#print axioms Tor51933.tr51933
#print axioms Tor51933.n_ne
#print axioms Tor51933.H51933
