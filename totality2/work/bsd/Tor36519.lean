/-
  bsd/Tor36519.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 36519, ps = [2, 3, 7, 37, 47] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td36519, tr36519, h0n_36519, hn0_36519, hm0_36519, H36519
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor36519
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n36519 : Q := nz 36519
def tK : List Bool := [false, true, true, true, true]
def fK : List Bool := [true, true, true, true, true]
def P36519 : List Nat := [2, 3, 7, 37, 47]

theorem negQ_n : negQ n36519 = normQ (-36519) 1 one_pos' := negQ_nz 36519

theorem e0n : sub ratR zeroQ n36519 = castQ (clsL true P36519 tK * (1 * 1)) := cvalI 0 36519 _ rfl
theorem e0m : sub ratR zeroQ (negQ n36519) = castQ (clsL false P36519 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-36519) _ rfl
theorem en0 : sub ratR n36519 zeroQ = castQ (clsL false P36519 tK * (1 * 1)) := cvalI 36519 0 _ rfl
theorem enm : sub ratR n36519 (negQ n36519) = castQ (clsL false P36519 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 36519 (-36519) _ rfl
theorem em0 : sub ratR (negQ n36519) zeroQ = castQ (clsL true P36519 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-36519) 0 _ rfl
theorem emn : sub ratR (negQ n36519) n36519 = castQ (clsL true P36519 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-36519) 36519 _ rfl

/-- **The torsion data of E_36519.** -/
def td36519 : TorData n36519 P36519 where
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

theorem chk_36519 : chkL P36519 = true := rfl
theorem pos_36519 : posL P36519 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P36519) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_36519 : ∀ T : Q, sub ratR zeroQ n36519 ≠ ratR.mul T T :=
  nonsq_of P36519 chk_36519 pos_36519 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_36519 : ∀ T : Q, sub ratR n36519 zeroQ ≠ ratR.mul T T :=
  nonsq_of P36519 chk_36519 pos_36519 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_36519 : ∀ T : Q, sub ratR (negQ n36519) zeroQ ≠ ratR.mul T T :=
  nonsq_of P36519 chk_36519 pos_36519 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr36519 : TorRel n36519 P36519 td36519 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n36519 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H36519 : Hyp n36519 P36519 td36519 :=
  ⟨chk_36519, pos_36519, tr36519, n_ne, h0n_36519, hn0_36519, hm0_36519⟩

end Tor36519

#print axioms Tor36519.negQ_n
#print axioms Tor36519.e0n
#print axioms Tor36519.e0m
#print axioms Tor36519.en0
#print axioms Tor36519.enm
#print axioms Tor36519.em0
#print axioms Tor36519.emn
#print axioms Tor36519.chk_36519
#print axioms Tor36519.pos_36519
#print axioms Tor36519.tK_ne'
#print axioms Tor36519.h0n_36519
#print axioms Tor36519.hn0_36519
#print axioms Tor36519.hm0_36519
#print axioms Tor36519.tr36519
#print axioms Tor36519.n_ne
#print axioms Tor36519.H36519
