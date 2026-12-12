/-
  bsd/Tor60415.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 60415, ps = [2, 5, 43, 281] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td60415, tr60415, h0n_60415, hn0_60415, hm0_60415, H60415
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor60415
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n60415 : Q := nz 60415
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P60415 : List Nat := [2, 5, 43, 281]

theorem negQ_n : negQ n60415 = normQ (-60415) 1 one_pos' := negQ_nz 60415

theorem e0n : sub ratR zeroQ n60415 = castQ (clsL true P60415 tK * (1 * 1)) := cvalI 0 60415 _ rfl
theorem e0m : sub ratR zeroQ (negQ n60415) = castQ (clsL false P60415 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-60415) _ rfl
theorem en0 : sub ratR n60415 zeroQ = castQ (clsL false P60415 tK * (1 * 1)) := cvalI 60415 0 _ rfl
theorem enm : sub ratR n60415 (negQ n60415) = castQ (clsL false P60415 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 60415 (-60415) _ rfl
theorem em0 : sub ratR (negQ n60415) zeroQ = castQ (clsL true P60415 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-60415) 0 _ rfl
theorem emn : sub ratR (negQ n60415) n60415 = castQ (clsL true P60415 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-60415) 60415 _ rfl

/-- **The torsion data of E_60415.** -/
def td60415 : TorData n60415 P60415 where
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

theorem chk_60415 : chkL P60415 = true := rfl
theorem pos_60415 : posL P60415 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P60415) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_60415 : ∀ T : Q, sub ratR zeroQ n60415 ≠ ratR.mul T T :=
  nonsq_of P60415 chk_60415 pos_60415 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_60415 : ∀ T : Q, sub ratR n60415 zeroQ ≠ ratR.mul T T :=
  nonsq_of P60415 chk_60415 pos_60415 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_60415 : ∀ T : Q, sub ratR (negQ n60415) zeroQ ≠ ratR.mul T T :=
  nonsq_of P60415 chk_60415 pos_60415 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr60415 : TorRel n60415 P60415 td60415 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n60415 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H60415 : Hyp n60415 P60415 td60415 :=
  ⟨chk_60415, pos_60415, tr60415, n_ne, h0n_60415, hn0_60415, hm0_60415⟩

end Tor60415

#print axioms Tor60415.negQ_n
#print axioms Tor60415.e0n
#print axioms Tor60415.e0m
#print axioms Tor60415.en0
#print axioms Tor60415.enm
#print axioms Tor60415.em0
#print axioms Tor60415.emn
#print axioms Tor60415.chk_60415
#print axioms Tor60415.pos_60415
#print axioms Tor60415.tK_ne'
#print axioms Tor60415.h0n_60415
#print axioms Tor60415.hn0_60415
#print axioms Tor60415.hm0_60415
#print axioms Tor60415.tr60415
#print axioms Tor60415.n_ne
#print axioms Tor60415.H60415
