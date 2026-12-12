/-
  bsd/Tor70941.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 70941, ps = [2, 3, 13, 17, 107] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td70941, tr70941, h0n_70941, hn0_70941, hm0_70941, H70941
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor70941
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n70941 : Q := nz 70941
def tK : List Bool := [false, true, true, true, true]
def fK : List Bool := [true, true, true, true, true]
def P70941 : List Nat := [2, 3, 13, 17, 107]

theorem negQ_n : negQ n70941 = normQ (-70941) 1 one_pos' := negQ_nz 70941

theorem e0n : sub ratR zeroQ n70941 = castQ (clsL true P70941 tK * (1 * 1)) := cvalI 0 70941 _ rfl
theorem e0m : sub ratR zeroQ (negQ n70941) = castQ (clsL false P70941 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-70941) _ rfl
theorem en0 : sub ratR n70941 zeroQ = castQ (clsL false P70941 tK * (1 * 1)) := cvalI 70941 0 _ rfl
theorem enm : sub ratR n70941 (negQ n70941) = castQ (clsL false P70941 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 70941 (-70941) _ rfl
theorem em0 : sub ratR (negQ n70941) zeroQ = castQ (clsL true P70941 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-70941) 0 _ rfl
theorem emn : sub ratR (negQ n70941) n70941 = castQ (clsL true P70941 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-70941) 70941 _ rfl

/-- **The torsion data of E_70941.** -/
def td70941 : TorData n70941 P70941 where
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

theorem chk_70941 : chkL P70941 = true := rfl
theorem pos_70941 : posL P70941 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P70941) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_70941 : ∀ T : Q, sub ratR zeroQ n70941 ≠ ratR.mul T T :=
  nonsq_of P70941 chk_70941 pos_70941 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_70941 : ∀ T : Q, sub ratR n70941 zeroQ ≠ ratR.mul T T :=
  nonsq_of P70941 chk_70941 pos_70941 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_70941 : ∀ T : Q, sub ratR (negQ n70941) zeroQ ≠ ratR.mul T T :=
  nonsq_of P70941 chk_70941 pos_70941 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr70941 : TorRel n70941 P70941 td70941 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n70941 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H70941 : Hyp n70941 P70941 td70941 :=
  ⟨chk_70941, pos_70941, tr70941, n_ne, h0n_70941, hn0_70941, hm0_70941⟩

end Tor70941

#print axioms Tor70941.negQ_n
#print axioms Tor70941.e0n
#print axioms Tor70941.e0m
#print axioms Tor70941.en0
#print axioms Tor70941.enm
#print axioms Tor70941.em0
#print axioms Tor70941.emn
#print axioms Tor70941.chk_70941
#print axioms Tor70941.pos_70941
#print axioms Tor70941.tK_ne'
#print axioms Tor70941.h0n_70941
#print axioms Tor70941.hn0_70941
#print axioms Tor70941.hm0_70941
#print axioms Tor70941.tr70941
#print axioms Tor70941.n_ne
#print axioms Tor70941.H70941
