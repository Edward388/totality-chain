/-
  bsd/Tor38982.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 38982, ps = [2, 3, 73, 89] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td38982, tr38982, h0n_38982, hn0_38982, hm0_38982, H38982
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor38982
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n38982 : Q := nz 38982
def tK : List Bool := [true, true, true, true]
def fK : List Bool := [false, true, true, true]
def P38982 : List Nat := [2, 3, 73, 89]

theorem negQ_n : negQ n38982 = normQ (-38982) 1 one_pos' := negQ_nz 38982

theorem e0n : sub ratR zeroQ n38982 = castQ (clsL true P38982 tK * (1 * 1)) := cvalI 0 38982 _ rfl
theorem e0m : sub ratR zeroQ (negQ n38982) = castQ (clsL false P38982 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-38982) _ rfl
theorem en0 : sub ratR n38982 zeroQ = castQ (clsL false P38982 tK * (1 * 1)) := cvalI 38982 0 _ rfl
theorem enm : sub ratR n38982 (negQ n38982) = castQ (clsL false P38982 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 38982 (-38982) _ rfl
theorem em0 : sub ratR (negQ n38982) zeroQ = castQ (clsL true P38982 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-38982) 0 _ rfl
theorem emn : sub ratR (negQ n38982) n38982 = castQ (clsL true P38982 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-38982) 38982 _ rfl

/-- **The torsion data of E_38982.** -/
def td38982 : TorData n38982 P38982 where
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

theorem chk_38982 : chkL P38982 = true := rfl
theorem pos_38982 : posL P38982 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P38982) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_38982 : ∀ T : Q, sub ratR zeroQ n38982 ≠ ratR.mul T T :=
  nonsq_of P38982 chk_38982 pos_38982 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_38982 : ∀ T : Q, sub ratR n38982 zeroQ ≠ ratR.mul T T :=
  nonsq_of P38982 chk_38982 pos_38982 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_38982 : ∀ T : Q, sub ratR (negQ n38982) zeroQ ≠ ratR.mul T T :=
  nonsq_of P38982 chk_38982 pos_38982 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr38982 : TorRel n38982 P38982 td38982 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n38982 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H38982 : Hyp n38982 P38982 td38982 :=
  ⟨chk_38982, pos_38982, tr38982, n_ne, h0n_38982, hn0_38982, hm0_38982⟩

end Tor38982

#print axioms Tor38982.negQ_n
#print axioms Tor38982.e0n
#print axioms Tor38982.e0m
#print axioms Tor38982.en0
#print axioms Tor38982.enm
#print axioms Tor38982.em0
#print axioms Tor38982.emn
#print axioms Tor38982.chk_38982
#print axioms Tor38982.pos_38982
#print axioms Tor38982.tK_ne'
#print axioms Tor38982.h0n_38982
#print axioms Tor38982.hn0_38982
#print axioms Tor38982.hm0_38982
#print axioms Tor38982.tr38982
#print axioms Tor38982.n_ne
#print axioms Tor38982.H38982
