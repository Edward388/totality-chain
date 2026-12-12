/-
  bsd/Tor13317.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 13317, ps = [2, 3, 23, 193] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td13317, tr13317, h0n_13317, hn0_13317, hm0_13317, H13317
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor13317
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n13317 : Q := nz 13317
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P13317 : List Nat := [2, 3, 23, 193]

theorem negQ_n : negQ n13317 = normQ (-13317) 1 one_pos' := negQ_nz 13317

theorem e0n : sub ratR zeroQ n13317 = castQ (clsL true P13317 tK * (1 * 1)) := cvalI 0 13317 _ rfl
theorem e0m : sub ratR zeroQ (negQ n13317) = castQ (clsL false P13317 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-13317) _ rfl
theorem en0 : sub ratR n13317 zeroQ = castQ (clsL false P13317 tK * (1 * 1)) := cvalI 13317 0 _ rfl
theorem enm : sub ratR n13317 (negQ n13317) = castQ (clsL false P13317 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 13317 (-13317) _ rfl
theorem em0 : sub ratR (negQ n13317) zeroQ = castQ (clsL true P13317 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-13317) 0 _ rfl
theorem emn : sub ratR (negQ n13317) n13317 = castQ (clsL true P13317 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-13317) 13317 _ rfl

/-- **The torsion data of E_13317.** -/
def td13317 : TorData n13317 P13317 where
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

theorem chk_13317 : chkL P13317 = true := rfl
theorem pos_13317 : posL P13317 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P13317) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_13317 : ∀ T : Q, sub ratR zeroQ n13317 ≠ ratR.mul T T :=
  nonsq_of P13317 chk_13317 pos_13317 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_13317 : ∀ T : Q, sub ratR n13317 zeroQ ≠ ratR.mul T T :=
  nonsq_of P13317 chk_13317 pos_13317 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_13317 : ∀ T : Q, sub ratR (negQ n13317) zeroQ ≠ ratR.mul T T :=
  nonsq_of P13317 chk_13317 pos_13317 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr13317 : TorRel n13317 P13317 td13317 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n13317 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H13317 : Hyp n13317 P13317 td13317 :=
  ⟨chk_13317, pos_13317, tr13317, n_ne, h0n_13317, hn0_13317, hm0_13317⟩

end Tor13317

#print axioms Tor13317.negQ_n
#print axioms Tor13317.e0n
#print axioms Tor13317.e0m
#print axioms Tor13317.en0
#print axioms Tor13317.enm
#print axioms Tor13317.em0
#print axioms Tor13317.emn
#print axioms Tor13317.chk_13317
#print axioms Tor13317.pos_13317
#print axioms Tor13317.tK_ne'
#print axioms Tor13317.h0n_13317
#print axioms Tor13317.hn0_13317
#print axioms Tor13317.hm0_13317
#print axioms Tor13317.tr13317
#print axioms Tor13317.n_ne
#print axioms Tor13317.H13317
