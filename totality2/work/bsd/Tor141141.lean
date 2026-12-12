/-
  bsd/Tor141141.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 141141, ps = [2, 3, 7, 11, 13, 47] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td141141, tr141141, h0n_141141, hn0_141141, hm0_141141, H141141
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor141141
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n141141 : Q := nz 141141
def tK : List Bool := [false, true, true, true, true, true]
def fK : List Bool := [true, true, true, true, true, true]
def P141141 : List Nat := [2, 3, 7, 11, 13, 47]

theorem negQ_n : negQ n141141 = normQ (-141141) 1 one_pos' := negQ_nz 141141

theorem e0n : sub ratR zeroQ n141141 = castQ (clsL true P141141 tK * (1 * 1)) := cvalI 0 141141 _ rfl
theorem e0m : sub ratR zeroQ (negQ n141141) = castQ (clsL false P141141 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-141141) _ rfl
theorem en0 : sub ratR n141141 zeroQ = castQ (clsL false P141141 tK * (1 * 1)) := cvalI 141141 0 _ rfl
theorem enm : sub ratR n141141 (negQ n141141) = castQ (clsL false P141141 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 141141 (-141141) _ rfl
theorem em0 : sub ratR (negQ n141141) zeroQ = castQ (clsL true P141141 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-141141) 0 _ rfl
theorem emn : sub ratR (negQ n141141) n141141 = castQ (clsL true P141141 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-141141) 141141 _ rfl

/-- **The torsion data of E_141141.** -/
def td141141 : TorData n141141 P141141 where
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

theorem chk_141141 : chkL P141141 = true := rfl
theorem pos_141141 : posL P141141 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P141141) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_141141 : ∀ T : Q, sub ratR zeroQ n141141 ≠ ratR.mul T T :=
  nonsq_of P141141 chk_141141 pos_141141 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_141141 : ∀ T : Q, sub ratR n141141 zeroQ ≠ ratR.mul T T :=
  nonsq_of P141141 chk_141141 pos_141141 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_141141 : ∀ T : Q, sub ratR (negQ n141141) zeroQ ≠ ratR.mul T T :=
  nonsq_of P141141 chk_141141 pos_141141 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr141141 : TorRel n141141 P141141 td141141 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n141141 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H141141 : Hyp n141141 P141141 td141141 :=
  ⟨chk_141141, pos_141141, tr141141, n_ne, h0n_141141, hn0_141141, hm0_141141⟩

end Tor141141

#print axioms Tor141141.negQ_n
#print axioms Tor141141.e0n
#print axioms Tor141141.e0m
#print axioms Tor141141.en0
#print axioms Tor141141.enm
#print axioms Tor141141.em0
#print axioms Tor141141.emn
#print axioms Tor141141.chk_141141
#print axioms Tor141141.pos_141141
#print axioms Tor141141.tK_ne'
#print axioms Tor141141.h0n_141141
#print axioms Tor141141.hn0_141141
#print axioms Tor141141.hm0_141141
#print axioms Tor141141.tr141141
#print axioms Tor141141.n_ne
#print axioms Tor141141.H141141
