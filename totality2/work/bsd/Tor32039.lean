/-
  bsd/Tor32039.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 32039, ps = [2, 7, 23, 199] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td32039, tr32039, h0n_32039, hn0_32039, hm0_32039, H32039
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor32039
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n32039 : Q := nz 32039
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P32039 : List Nat := [2, 7, 23, 199]

theorem negQ_n : negQ n32039 = normQ (-32039) 1 one_pos' := negQ_nz 32039

theorem e0n : sub ratR zeroQ n32039 = castQ (clsL true P32039 tK * (1 * 1)) := cvalI 0 32039 _ rfl
theorem e0m : sub ratR zeroQ (negQ n32039) = castQ (clsL false P32039 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-32039) _ rfl
theorem en0 : sub ratR n32039 zeroQ = castQ (clsL false P32039 tK * (1 * 1)) := cvalI 32039 0 _ rfl
theorem enm : sub ratR n32039 (negQ n32039) = castQ (clsL false P32039 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 32039 (-32039) _ rfl
theorem em0 : sub ratR (negQ n32039) zeroQ = castQ (clsL true P32039 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-32039) 0 _ rfl
theorem emn : sub ratR (negQ n32039) n32039 = castQ (clsL true P32039 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-32039) 32039 _ rfl

/-- **The torsion data of E_32039.** -/
def td32039 : TorData n32039 P32039 where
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

theorem chk_32039 : chkL P32039 = true := rfl
theorem pos_32039 : posL P32039 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P32039) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_32039 : ∀ T : Q, sub ratR zeroQ n32039 ≠ ratR.mul T T :=
  nonsq_of P32039 chk_32039 pos_32039 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_32039 : ∀ T : Q, sub ratR n32039 zeroQ ≠ ratR.mul T T :=
  nonsq_of P32039 chk_32039 pos_32039 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_32039 : ∀ T : Q, sub ratR (negQ n32039) zeroQ ≠ ratR.mul T T :=
  nonsq_of P32039 chk_32039 pos_32039 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr32039 : TorRel n32039 P32039 td32039 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n32039 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H32039 : Hyp n32039 P32039 td32039 :=
  ⟨chk_32039, pos_32039, tr32039, n_ne, h0n_32039, hn0_32039, hm0_32039⟩

end Tor32039

#print axioms Tor32039.negQ_n
#print axioms Tor32039.e0n
#print axioms Tor32039.e0m
#print axioms Tor32039.en0
#print axioms Tor32039.enm
#print axioms Tor32039.em0
#print axioms Tor32039.emn
#print axioms Tor32039.chk_32039
#print axioms Tor32039.pos_32039
#print axioms Tor32039.tK_ne'
#print axioms Tor32039.h0n_32039
#print axioms Tor32039.hn0_32039
#print axioms Tor32039.hm0_32039
#print axioms Tor32039.tr32039
#print axioms Tor32039.n_ne
#print axioms Tor32039.H32039
