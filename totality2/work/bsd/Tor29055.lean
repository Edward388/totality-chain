/-
  bsd/Tor29055.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 29055, ps = [2, 3, 5, 13, 149] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td29055, tr29055, h0n_29055, hn0_29055, hm0_29055, H29055
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor29055
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n29055 : Q := nz 29055
def tK : List Bool := [false, true, true, true, true]
def fK : List Bool := [true, true, true, true, true]
def P29055 : List Nat := [2, 3, 5, 13, 149]

theorem negQ_n : negQ n29055 = normQ (-29055) 1 one_pos' := negQ_nz 29055

theorem e0n : sub ratR zeroQ n29055 = castQ (clsL true P29055 tK * (1 * 1)) := cvalI 0 29055 _ rfl
theorem e0m : sub ratR zeroQ (negQ n29055) = castQ (clsL false P29055 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-29055) _ rfl
theorem en0 : sub ratR n29055 zeroQ = castQ (clsL false P29055 tK * (1 * 1)) := cvalI 29055 0 _ rfl
theorem enm : sub ratR n29055 (negQ n29055) = castQ (clsL false P29055 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 29055 (-29055) _ rfl
theorem em0 : sub ratR (negQ n29055) zeroQ = castQ (clsL true P29055 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-29055) 0 _ rfl
theorem emn : sub ratR (negQ n29055) n29055 = castQ (clsL true P29055 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-29055) 29055 _ rfl

/-- **The torsion data of E_29055.** -/
def td29055 : TorData n29055 P29055 where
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

theorem chk_29055 : chkL P29055 = true := rfl
theorem pos_29055 : posL P29055 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P29055) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_29055 : ∀ T : Q, sub ratR zeroQ n29055 ≠ ratR.mul T T :=
  nonsq_of P29055 chk_29055 pos_29055 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_29055 : ∀ T : Q, sub ratR n29055 zeroQ ≠ ratR.mul T T :=
  nonsq_of P29055 chk_29055 pos_29055 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_29055 : ∀ T : Q, sub ratR (negQ n29055) zeroQ ≠ ratR.mul T T :=
  nonsq_of P29055 chk_29055 pos_29055 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr29055 : TorRel n29055 P29055 td29055 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n29055 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H29055 : Hyp n29055 P29055 td29055 :=
  ⟨chk_29055, pos_29055, tr29055, n_ne, h0n_29055, hn0_29055, hm0_29055⟩

end Tor29055

#print axioms Tor29055.negQ_n
#print axioms Tor29055.e0n
#print axioms Tor29055.e0m
#print axioms Tor29055.en0
#print axioms Tor29055.enm
#print axioms Tor29055.em0
#print axioms Tor29055.emn
#print axioms Tor29055.chk_29055
#print axioms Tor29055.pos_29055
#print axioms Tor29055.tK_ne'
#print axioms Tor29055.h0n_29055
#print axioms Tor29055.hn0_29055
#print axioms Tor29055.hm0_29055
#print axioms Tor29055.tr29055
#print axioms Tor29055.n_ne
#print axioms Tor29055.H29055
