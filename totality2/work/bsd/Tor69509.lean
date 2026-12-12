/-
  bsd/Tor69509.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 69509, ps = [2, 11, 71, 89] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td69509, tr69509, h0n_69509, hn0_69509, hm0_69509, H69509
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor69509
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n69509 : Q := nz 69509
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P69509 : List Nat := [2, 11, 71, 89]

theorem negQ_n : negQ n69509 = normQ (-69509) 1 one_pos' := negQ_nz 69509

theorem e0n : sub ratR zeroQ n69509 = castQ (clsL true P69509 tK * (1 * 1)) := cvalI 0 69509 _ rfl
theorem e0m : sub ratR zeroQ (negQ n69509) = castQ (clsL false P69509 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-69509) _ rfl
theorem en0 : sub ratR n69509 zeroQ = castQ (clsL false P69509 tK * (1 * 1)) := cvalI 69509 0 _ rfl
theorem enm : sub ratR n69509 (negQ n69509) = castQ (clsL false P69509 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 69509 (-69509) _ rfl
theorem em0 : sub ratR (negQ n69509) zeroQ = castQ (clsL true P69509 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-69509) 0 _ rfl
theorem emn : sub ratR (negQ n69509) n69509 = castQ (clsL true P69509 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-69509) 69509 _ rfl

/-- **The torsion data of E_69509.** -/
def td69509 : TorData n69509 P69509 where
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

theorem chk_69509 : chkL P69509 = true := rfl
theorem pos_69509 : posL P69509 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P69509) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_69509 : ∀ T : Q, sub ratR zeroQ n69509 ≠ ratR.mul T T :=
  nonsq_of P69509 chk_69509 pos_69509 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_69509 : ∀ T : Q, sub ratR n69509 zeroQ ≠ ratR.mul T T :=
  nonsq_of P69509 chk_69509 pos_69509 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_69509 : ∀ T : Q, sub ratR (negQ n69509) zeroQ ≠ ratR.mul T T :=
  nonsq_of P69509 chk_69509 pos_69509 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr69509 : TorRel n69509 P69509 td69509 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n69509 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H69509 : Hyp n69509 P69509 td69509 :=
  ⟨chk_69509, pos_69509, tr69509, n_ne, h0n_69509, hn0_69509, hm0_69509⟩

end Tor69509

#print axioms Tor69509.negQ_n
#print axioms Tor69509.e0n
#print axioms Tor69509.e0m
#print axioms Tor69509.en0
#print axioms Tor69509.enm
#print axioms Tor69509.em0
#print axioms Tor69509.emn
#print axioms Tor69509.chk_69509
#print axioms Tor69509.pos_69509
#print axioms Tor69509.tK_ne'
#print axioms Tor69509.h0n_69509
#print axioms Tor69509.hn0_69509
#print axioms Tor69509.hm0_69509
#print axioms Tor69509.tr69509
#print axioms Tor69509.n_ne
#print axioms Tor69509.H69509
