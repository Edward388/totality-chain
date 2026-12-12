/-
  bsd/Tor32318.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 32318, ps = [2, 11, 13, 113] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td32318, tr32318, h0n_32318, hn0_32318, hm0_32318, H32318
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor32318
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n32318 : Q := nz 32318
def tK : List Bool := [true, true, true, true]
def fK : List Bool := [false, true, true, true]
def P32318 : List Nat := [2, 11, 13, 113]

theorem negQ_n : negQ n32318 = normQ (-32318) 1 one_pos' := negQ_nz 32318

theorem e0n : sub ratR zeroQ n32318 = castQ (clsL true P32318 tK * (1 * 1)) := cvalI 0 32318 _ rfl
theorem e0m : sub ratR zeroQ (negQ n32318) = castQ (clsL false P32318 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-32318) _ rfl
theorem en0 : sub ratR n32318 zeroQ = castQ (clsL false P32318 tK * (1 * 1)) := cvalI 32318 0 _ rfl
theorem enm : sub ratR n32318 (negQ n32318) = castQ (clsL false P32318 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 32318 (-32318) _ rfl
theorem em0 : sub ratR (negQ n32318) zeroQ = castQ (clsL true P32318 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-32318) 0 _ rfl
theorem emn : sub ratR (negQ n32318) n32318 = castQ (clsL true P32318 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-32318) 32318 _ rfl

/-- **The torsion data of E_32318.** -/
def td32318 : TorData n32318 P32318 where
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

theorem chk_32318 : chkL P32318 = true := rfl
theorem pos_32318 : posL P32318 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P32318) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_32318 : ∀ T : Q, sub ratR zeroQ n32318 ≠ ratR.mul T T :=
  nonsq_of P32318 chk_32318 pos_32318 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_32318 : ∀ T : Q, sub ratR n32318 zeroQ ≠ ratR.mul T T :=
  nonsq_of P32318 chk_32318 pos_32318 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_32318 : ∀ T : Q, sub ratR (negQ n32318) zeroQ ≠ ratR.mul T T :=
  nonsq_of P32318 chk_32318 pos_32318 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr32318 : TorRel n32318 P32318 td32318 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n32318 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H32318 : Hyp n32318 P32318 td32318 :=
  ⟨chk_32318, pos_32318, tr32318, n_ne, h0n_32318, hn0_32318, hm0_32318⟩

end Tor32318

#print axioms Tor32318.negQ_n
#print axioms Tor32318.e0n
#print axioms Tor32318.e0m
#print axioms Tor32318.en0
#print axioms Tor32318.enm
#print axioms Tor32318.em0
#print axioms Tor32318.emn
#print axioms Tor32318.chk_32318
#print axioms Tor32318.pos_32318
#print axioms Tor32318.tK_ne'
#print axioms Tor32318.h0n_32318
#print axioms Tor32318.hn0_32318
#print axioms Tor32318.hm0_32318
#print axioms Tor32318.tr32318
#print axioms Tor32318.n_ne
#print axioms Tor32318.H32318
