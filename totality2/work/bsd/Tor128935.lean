/-
  bsd/Tor128935.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 128935, ps = [2, 5, 107, 241] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td128935, tr128935, h0n_128935, hn0_128935, hm0_128935, H128935
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor128935
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n128935 : Q := nz 128935
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P128935 : List Nat := [2, 5, 107, 241]

theorem negQ_n : negQ n128935 = normQ (-128935) 1 one_pos' := negQ_nz 128935

theorem e0n : sub ratR zeroQ n128935 = castQ (clsL true P128935 tK * (1 * 1)) := cvalI 0 128935 _ rfl
theorem e0m : sub ratR zeroQ (negQ n128935) = castQ (clsL false P128935 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-128935) _ rfl
theorem en0 : sub ratR n128935 zeroQ = castQ (clsL false P128935 tK * (1 * 1)) := cvalI 128935 0 _ rfl
theorem enm : sub ratR n128935 (negQ n128935) = castQ (clsL false P128935 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 128935 (-128935) _ rfl
theorem em0 : sub ratR (negQ n128935) zeroQ = castQ (clsL true P128935 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-128935) 0 _ rfl
theorem emn : sub ratR (negQ n128935) n128935 = castQ (clsL true P128935 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-128935) 128935 _ rfl

/-- **The torsion data of E_128935.** -/
def td128935 : TorData n128935 P128935 where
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

theorem chk_128935 : chkL P128935 = true := rfl
theorem pos_128935 : posL P128935 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P128935) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_128935 : ∀ T : Q, sub ratR zeroQ n128935 ≠ ratR.mul T T :=
  nonsq_of P128935 chk_128935 pos_128935 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_128935 : ∀ T : Q, sub ratR n128935 zeroQ ≠ ratR.mul T T :=
  nonsq_of P128935 chk_128935 pos_128935 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_128935 : ∀ T : Q, sub ratR (negQ n128935) zeroQ ≠ ratR.mul T T :=
  nonsq_of P128935 chk_128935 pos_128935 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr128935 : TorRel n128935 P128935 td128935 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n128935 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H128935 : Hyp n128935 P128935 td128935 :=
  ⟨chk_128935, pos_128935, tr128935, n_ne, h0n_128935, hn0_128935, hm0_128935⟩

end Tor128935

#print axioms Tor128935.negQ_n
#print axioms Tor128935.e0n
#print axioms Tor128935.e0m
#print axioms Tor128935.en0
#print axioms Tor128935.enm
#print axioms Tor128935.em0
#print axioms Tor128935.emn
#print axioms Tor128935.chk_128935
#print axioms Tor128935.pos_128935
#print axioms Tor128935.tK_ne'
#print axioms Tor128935.h0n_128935
#print axioms Tor128935.hn0_128935
#print axioms Tor128935.hm0_128935
#print axioms Tor128935.tr128935
#print axioms Tor128935.n_ne
#print axioms Tor128935.H128935
