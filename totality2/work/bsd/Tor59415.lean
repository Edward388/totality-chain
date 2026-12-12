/-
  bsd/Tor59415.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 59415, ps = [2, 3, 5, 17, 233] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td59415, tr59415, h0n_59415, hn0_59415, hm0_59415, H59415
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor59415
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n59415 : Q := nz 59415
def tK : List Bool := [false, true, true, true, true]
def fK : List Bool := [true, true, true, true, true]
def P59415 : List Nat := [2, 3, 5, 17, 233]

theorem negQ_n : negQ n59415 = normQ (-59415) 1 one_pos' := negQ_nz 59415

theorem e0n : sub ratR zeroQ n59415 = castQ (clsL true P59415 tK * (1 * 1)) := cvalI 0 59415 _ rfl
theorem e0m : sub ratR zeroQ (negQ n59415) = castQ (clsL false P59415 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-59415) _ rfl
theorem en0 : sub ratR n59415 zeroQ = castQ (clsL false P59415 tK * (1 * 1)) := cvalI 59415 0 _ rfl
theorem enm : sub ratR n59415 (negQ n59415) = castQ (clsL false P59415 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 59415 (-59415) _ rfl
theorem em0 : sub ratR (negQ n59415) zeroQ = castQ (clsL true P59415 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-59415) 0 _ rfl
theorem emn : sub ratR (negQ n59415) n59415 = castQ (clsL true P59415 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-59415) 59415 _ rfl

/-- **The torsion data of E_59415.** -/
def td59415 : TorData n59415 P59415 where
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

theorem chk_59415 : chkL P59415 = true := rfl
theorem pos_59415 : posL P59415 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P59415) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_59415 : ∀ T : Q, sub ratR zeroQ n59415 ≠ ratR.mul T T :=
  nonsq_of P59415 chk_59415 pos_59415 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_59415 : ∀ T : Q, sub ratR n59415 zeroQ ≠ ratR.mul T T :=
  nonsq_of P59415 chk_59415 pos_59415 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_59415 : ∀ T : Q, sub ratR (negQ n59415) zeroQ ≠ ratR.mul T T :=
  nonsq_of P59415 chk_59415 pos_59415 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr59415 : TorRel n59415 P59415 td59415 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n59415 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H59415 : Hyp n59415 P59415 td59415 :=
  ⟨chk_59415, pos_59415, tr59415, n_ne, h0n_59415, hn0_59415, hm0_59415⟩

end Tor59415

#print axioms Tor59415.negQ_n
#print axioms Tor59415.e0n
#print axioms Tor59415.e0m
#print axioms Tor59415.en0
#print axioms Tor59415.enm
#print axioms Tor59415.em0
#print axioms Tor59415.emn
#print axioms Tor59415.chk_59415
#print axioms Tor59415.pos_59415
#print axioms Tor59415.tK_ne'
#print axioms Tor59415.h0n_59415
#print axioms Tor59415.hn0_59415
#print axioms Tor59415.hm0_59415
#print axioms Tor59415.tr59415
#print axioms Tor59415.n_ne
#print axioms Tor59415.H59415
