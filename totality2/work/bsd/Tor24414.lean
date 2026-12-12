/-
  bsd/Tor24414.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 24414, ps = [2, 3, 13, 313] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td24414, tr24414, h0n_24414, hn0_24414, hm0_24414, H24414
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor24414
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n24414 : Q := nz 24414
def tK : List Bool := [true, true, true, true]
def fK : List Bool := [false, true, true, true]
def P24414 : List Nat := [2, 3, 13, 313]

theorem negQ_n : negQ n24414 = normQ (-24414) 1 one_pos' := negQ_nz 24414

theorem e0n : sub ratR zeroQ n24414 = castQ (clsL true P24414 tK * (1 * 1)) := cvalI 0 24414 _ rfl
theorem e0m : sub ratR zeroQ (negQ n24414) = castQ (clsL false P24414 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-24414) _ rfl
theorem en0 : sub ratR n24414 zeroQ = castQ (clsL false P24414 tK * (1 * 1)) := cvalI 24414 0 _ rfl
theorem enm : sub ratR n24414 (negQ n24414) = castQ (clsL false P24414 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 24414 (-24414) _ rfl
theorem em0 : sub ratR (negQ n24414) zeroQ = castQ (clsL true P24414 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-24414) 0 _ rfl
theorem emn : sub ratR (negQ n24414) n24414 = castQ (clsL true P24414 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-24414) 24414 _ rfl

/-- **The torsion data of E_24414.** -/
def td24414 : TorData n24414 P24414 where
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

theorem chk_24414 : chkL P24414 = true := rfl
theorem pos_24414 : posL P24414 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P24414) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_24414 : ∀ T : Q, sub ratR zeroQ n24414 ≠ ratR.mul T T :=
  nonsq_of P24414 chk_24414 pos_24414 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_24414 : ∀ T : Q, sub ratR n24414 zeroQ ≠ ratR.mul T T :=
  nonsq_of P24414 chk_24414 pos_24414 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_24414 : ∀ T : Q, sub ratR (negQ n24414) zeroQ ≠ ratR.mul T T :=
  nonsq_of P24414 chk_24414 pos_24414 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr24414 : TorRel n24414 P24414 td24414 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n24414 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H24414 : Hyp n24414 P24414 td24414 :=
  ⟨chk_24414, pos_24414, tr24414, n_ne, h0n_24414, hn0_24414, hm0_24414⟩

end Tor24414

#print axioms Tor24414.negQ_n
#print axioms Tor24414.e0n
#print axioms Tor24414.e0m
#print axioms Tor24414.en0
#print axioms Tor24414.enm
#print axioms Tor24414.em0
#print axioms Tor24414.emn
#print axioms Tor24414.chk_24414
#print axioms Tor24414.pos_24414
#print axioms Tor24414.tK_ne'
#print axioms Tor24414.h0n_24414
#print axioms Tor24414.hn0_24414
#print axioms Tor24414.hm0_24414
#print axioms Tor24414.tr24414
#print axioms Tor24414.n_ne
#print axioms Tor24414.H24414
