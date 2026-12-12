/-
  bsd/Tor45118.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 45118, ps = [2, 17, 1327] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td45118, tr45118, h0n_45118, hn0_45118, hm0_45118, H45118
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor45118
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n45118 : Q := nz 45118
def tK : List Bool := [true, true, true]
def fK : List Bool := [false, true, true]
def P45118 : List Nat := [2, 17, 1327]

theorem negQ_n : negQ n45118 = normQ (-45118) 1 one_pos' := negQ_nz 45118

theorem e0n : sub ratR zeroQ n45118 = castQ (clsL true P45118 tK * (1 * 1)) := cvalI 0 45118 _ rfl
theorem e0m : sub ratR zeroQ (negQ n45118) = castQ (clsL false P45118 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-45118) _ rfl
theorem en0 : sub ratR n45118 zeroQ = castQ (clsL false P45118 tK * (1 * 1)) := cvalI 45118 0 _ rfl
theorem enm : sub ratR n45118 (negQ n45118) = castQ (clsL false P45118 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 45118 (-45118) _ rfl
theorem em0 : sub ratR (negQ n45118) zeroQ = castQ (clsL true P45118 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-45118) 0 _ rfl
theorem emn : sub ratR (negQ n45118) n45118 = castQ (clsL true P45118 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-45118) 45118 _ rfl

/-- **The torsion data of E_45118.** -/
def td45118 : TorData n45118 P45118 where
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

theorem chk_45118 : chkL P45118 = true := rfl
theorem pos_45118 : posL P45118 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P45118) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_45118 : ∀ T : Q, sub ratR zeroQ n45118 ≠ ratR.mul T T :=
  nonsq_of P45118 chk_45118 pos_45118 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_45118 : ∀ T : Q, sub ratR n45118 zeroQ ≠ ratR.mul T T :=
  nonsq_of P45118 chk_45118 pos_45118 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_45118 : ∀ T : Q, sub ratR (negQ n45118) zeroQ ≠ ratR.mul T T :=
  nonsq_of P45118 chk_45118 pos_45118 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr45118 : TorRel n45118 P45118 td45118 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n45118 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H45118 : Hyp n45118 P45118 td45118 :=
  ⟨chk_45118, pos_45118, tr45118, n_ne, h0n_45118, hn0_45118, hm0_45118⟩

end Tor45118

#print axioms Tor45118.negQ_n
#print axioms Tor45118.e0n
#print axioms Tor45118.e0m
#print axioms Tor45118.en0
#print axioms Tor45118.enm
#print axioms Tor45118.em0
#print axioms Tor45118.emn
#print axioms Tor45118.chk_45118
#print axioms Tor45118.pos_45118
#print axioms Tor45118.tK_ne'
#print axioms Tor45118.h0n_45118
#print axioms Tor45118.hn0_45118
#print axioms Tor45118.hm0_45118
#print axioms Tor45118.tr45118
#print axioms Tor45118.n_ne
#print axioms Tor45118.H45118
