/-
  bsd/Tor26245.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 26245, ps = [2, 5, 29, 181] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td26245, tr26245, h0n_26245, hn0_26245, hm0_26245, H26245
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor26245
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n26245 : Q := nz 26245
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P26245 : List Nat := [2, 5, 29, 181]

theorem negQ_n : negQ n26245 = normQ (-26245) 1 one_pos' := negQ_nz 26245

theorem e0n : sub ratR zeroQ n26245 = castQ (clsL true P26245 tK * (1 * 1)) := cvalI 0 26245 _ rfl
theorem e0m : sub ratR zeroQ (negQ n26245) = castQ (clsL false P26245 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-26245) _ rfl
theorem en0 : sub ratR n26245 zeroQ = castQ (clsL false P26245 tK * (1 * 1)) := cvalI 26245 0 _ rfl
theorem enm : sub ratR n26245 (negQ n26245) = castQ (clsL false P26245 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 26245 (-26245) _ rfl
theorem em0 : sub ratR (negQ n26245) zeroQ = castQ (clsL true P26245 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-26245) 0 _ rfl
theorem emn : sub ratR (negQ n26245) n26245 = castQ (clsL true P26245 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-26245) 26245 _ rfl

/-- **The torsion data of E_26245.** -/
def td26245 : TorData n26245 P26245 where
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

theorem chk_26245 : chkL P26245 = true := rfl
theorem pos_26245 : posL P26245 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P26245) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_26245 : ∀ T : Q, sub ratR zeroQ n26245 ≠ ratR.mul T T :=
  nonsq_of P26245 chk_26245 pos_26245 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_26245 : ∀ T : Q, sub ratR n26245 zeroQ ≠ ratR.mul T T :=
  nonsq_of P26245 chk_26245 pos_26245 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_26245 : ∀ T : Q, sub ratR (negQ n26245) zeroQ ≠ ratR.mul T T :=
  nonsq_of P26245 chk_26245 pos_26245 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr26245 : TorRel n26245 P26245 td26245 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n26245 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H26245 : Hyp n26245 P26245 td26245 :=
  ⟨chk_26245, pos_26245, tr26245, n_ne, h0n_26245, hn0_26245, hm0_26245⟩

end Tor26245

#print axioms Tor26245.negQ_n
#print axioms Tor26245.e0n
#print axioms Tor26245.e0m
#print axioms Tor26245.en0
#print axioms Tor26245.enm
#print axioms Tor26245.em0
#print axioms Tor26245.emn
#print axioms Tor26245.chk_26245
#print axioms Tor26245.pos_26245
#print axioms Tor26245.tK_ne'
#print axioms Tor26245.h0n_26245
#print axioms Tor26245.hn0_26245
#print axioms Tor26245.hm0_26245
#print axioms Tor26245.tr26245
#print axioms Tor26245.n_ne
#print axioms Tor26245.H26245
