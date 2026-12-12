/-
  bsd/Tor56406.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 56406, ps = [2, 3, 7, 17, 79] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td56406, tr56406, h0n_56406, hn0_56406, hm0_56406, H56406
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor56406
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n56406 : Q := nz 56406
def tK : List Bool := [true, true, true, true, true]
def fK : List Bool := [false, true, true, true, true]
def P56406 : List Nat := [2, 3, 7, 17, 79]

theorem negQ_n : negQ n56406 = normQ (-56406) 1 one_pos' := negQ_nz 56406

theorem e0n : sub ratR zeroQ n56406 = castQ (clsL true P56406 tK * (1 * 1)) := cvalI 0 56406 _ rfl
theorem e0m : sub ratR zeroQ (negQ n56406) = castQ (clsL false P56406 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-56406) _ rfl
theorem en0 : sub ratR n56406 zeroQ = castQ (clsL false P56406 tK * (1 * 1)) := cvalI 56406 0 _ rfl
theorem enm : sub ratR n56406 (negQ n56406) = castQ (clsL false P56406 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 56406 (-56406) _ rfl
theorem em0 : sub ratR (negQ n56406) zeroQ = castQ (clsL true P56406 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-56406) 0 _ rfl
theorem emn : sub ratR (negQ n56406) n56406 = castQ (clsL true P56406 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-56406) 56406 _ rfl

/-- **The torsion data of E_56406.** -/
def td56406 : TorData n56406 P56406 where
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

theorem chk_56406 : chkL P56406 = true := rfl
theorem pos_56406 : posL P56406 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P56406) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_56406 : ∀ T : Q, sub ratR zeroQ n56406 ≠ ratR.mul T T :=
  nonsq_of P56406 chk_56406 pos_56406 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_56406 : ∀ T : Q, sub ratR n56406 zeroQ ≠ ratR.mul T T :=
  nonsq_of P56406 chk_56406 pos_56406 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_56406 : ∀ T : Q, sub ratR (negQ n56406) zeroQ ≠ ratR.mul T T :=
  nonsq_of P56406 chk_56406 pos_56406 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr56406 : TorRel n56406 P56406 td56406 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n56406 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H56406 : Hyp n56406 P56406 td56406 :=
  ⟨chk_56406, pos_56406, tr56406, n_ne, h0n_56406, hn0_56406, hm0_56406⟩

end Tor56406

#print axioms Tor56406.negQ_n
#print axioms Tor56406.e0n
#print axioms Tor56406.e0m
#print axioms Tor56406.en0
#print axioms Tor56406.enm
#print axioms Tor56406.em0
#print axioms Tor56406.emn
#print axioms Tor56406.chk_56406
#print axioms Tor56406.pos_56406
#print axioms Tor56406.tK_ne'
#print axioms Tor56406.h0n_56406
#print axioms Tor56406.hn0_56406
#print axioms Tor56406.hm0_56406
#print axioms Tor56406.tr56406
#print axioms Tor56406.n_ne
#print axioms Tor56406.H56406
