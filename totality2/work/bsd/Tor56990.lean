/-
  bsd/Tor56990.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 56990, ps = [2, 5, 41, 139] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td56990, tr56990, h0n_56990, hn0_56990, hm0_56990, H56990
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor56990
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n56990 : Q := nz 56990
def tK : List Bool := [true, true, true, true]
def fK : List Bool := [false, true, true, true]
def P56990 : List Nat := [2, 5, 41, 139]

theorem negQ_n : negQ n56990 = normQ (-56990) 1 one_pos' := negQ_nz 56990

theorem e0n : sub ratR zeroQ n56990 = castQ (clsL true P56990 tK * (1 * 1)) := cvalI 0 56990 _ rfl
theorem e0m : sub ratR zeroQ (negQ n56990) = castQ (clsL false P56990 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-56990) _ rfl
theorem en0 : sub ratR n56990 zeroQ = castQ (clsL false P56990 tK * (1 * 1)) := cvalI 56990 0 _ rfl
theorem enm : sub ratR n56990 (negQ n56990) = castQ (clsL false P56990 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 56990 (-56990) _ rfl
theorem em0 : sub ratR (negQ n56990) zeroQ = castQ (clsL true P56990 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-56990) 0 _ rfl
theorem emn : sub ratR (negQ n56990) n56990 = castQ (clsL true P56990 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-56990) 56990 _ rfl

/-- **The torsion data of E_56990.** -/
def td56990 : TorData n56990 P56990 where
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

theorem chk_56990 : chkL P56990 = true := rfl
theorem pos_56990 : posL P56990 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P56990) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_56990 : ∀ T : Q, sub ratR zeroQ n56990 ≠ ratR.mul T T :=
  nonsq_of P56990 chk_56990 pos_56990 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_56990 : ∀ T : Q, sub ratR n56990 zeroQ ≠ ratR.mul T T :=
  nonsq_of P56990 chk_56990 pos_56990 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_56990 : ∀ T : Q, sub ratR (negQ n56990) zeroQ ≠ ratR.mul T T :=
  nonsq_of P56990 chk_56990 pos_56990 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr56990 : TorRel n56990 P56990 td56990 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n56990 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H56990 : Hyp n56990 P56990 td56990 :=
  ⟨chk_56990, pos_56990, tr56990, n_ne, h0n_56990, hn0_56990, hm0_56990⟩

end Tor56990

#print axioms Tor56990.negQ_n
#print axioms Tor56990.e0n
#print axioms Tor56990.e0m
#print axioms Tor56990.en0
#print axioms Tor56990.enm
#print axioms Tor56990.em0
#print axioms Tor56990.emn
#print axioms Tor56990.chk_56990
#print axioms Tor56990.pos_56990
#print axioms Tor56990.tK_ne'
#print axioms Tor56990.h0n_56990
#print axioms Tor56990.hn0_56990
#print axioms Tor56990.hm0_56990
#print axioms Tor56990.tr56990
#print axioms Tor56990.n_ne
#print axioms Tor56990.H56990
