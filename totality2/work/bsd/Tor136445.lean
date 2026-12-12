/-
  bsd/Tor136445.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 136445, ps = [2, 5, 29, 941] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td136445, tr136445, h0n_136445, hn0_136445, hm0_136445, H136445
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor136445
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n136445 : Q := nz 136445
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P136445 : List Nat := [2, 5, 29, 941]

theorem negQ_n : negQ n136445 = normQ (-136445) 1 one_pos' := negQ_nz 136445

theorem e0n : sub ratR zeroQ n136445 = castQ (clsL true P136445 tK * (1 * 1)) := cvalI 0 136445 _ rfl
theorem e0m : sub ratR zeroQ (negQ n136445) = castQ (clsL false P136445 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-136445) _ rfl
theorem en0 : sub ratR n136445 zeroQ = castQ (clsL false P136445 tK * (1 * 1)) := cvalI 136445 0 _ rfl
theorem enm : sub ratR n136445 (negQ n136445) = castQ (clsL false P136445 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 136445 (-136445) _ rfl
theorem em0 : sub ratR (negQ n136445) zeroQ = castQ (clsL true P136445 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-136445) 0 _ rfl
theorem emn : sub ratR (negQ n136445) n136445 = castQ (clsL true P136445 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-136445) 136445 _ rfl

/-- **The torsion data of E_136445.** -/
def td136445 : TorData n136445 P136445 where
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

theorem chk_136445 : chkL P136445 = true := rfl
theorem pos_136445 : posL P136445 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P136445) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_136445 : ∀ T : Q, sub ratR zeroQ n136445 ≠ ratR.mul T T :=
  nonsq_of P136445 chk_136445 pos_136445 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_136445 : ∀ T : Q, sub ratR n136445 zeroQ ≠ ratR.mul T T :=
  nonsq_of P136445 chk_136445 pos_136445 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_136445 : ∀ T : Q, sub ratR (negQ n136445) zeroQ ≠ ratR.mul T T :=
  nonsq_of P136445 chk_136445 pos_136445 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr136445 : TorRel n136445 P136445 td136445 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n136445 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H136445 : Hyp n136445 P136445 td136445 :=
  ⟨chk_136445, pos_136445, tr136445, n_ne, h0n_136445, hn0_136445, hm0_136445⟩

end Tor136445

#print axioms Tor136445.negQ_n
#print axioms Tor136445.e0n
#print axioms Tor136445.e0m
#print axioms Tor136445.en0
#print axioms Tor136445.enm
#print axioms Tor136445.em0
#print axioms Tor136445.emn
#print axioms Tor136445.chk_136445
#print axioms Tor136445.pos_136445
#print axioms Tor136445.tK_ne'
#print axioms Tor136445.h0n_136445
#print axioms Tor136445.hn0_136445
#print axioms Tor136445.hm0_136445
#print axioms Tor136445.tr136445
#print axioms Tor136445.n_ne
#print axioms Tor136445.H136445
