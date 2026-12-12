/-
  bsd/Tor104006.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 104006, ps = [2, 7, 17, 19, 23] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td104006, tr104006, h0n_104006, hn0_104006, hm0_104006, H104006
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor104006
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n104006 : Q := nz 104006
def tK : List Bool := [true, true, true, true, true]
def fK : List Bool := [false, true, true, true, true]
def P104006 : List Nat := [2, 7, 17, 19, 23]

theorem negQ_n : negQ n104006 = normQ (-104006) 1 one_pos' := negQ_nz 104006

theorem e0n : sub ratR zeroQ n104006 = castQ (clsL true P104006 tK * (1 * 1)) := cvalI 0 104006 _ rfl
theorem e0m : sub ratR zeroQ (negQ n104006) = castQ (clsL false P104006 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-104006) _ rfl
theorem en0 : sub ratR n104006 zeroQ = castQ (clsL false P104006 tK * (1 * 1)) := cvalI 104006 0 _ rfl
theorem enm : sub ratR n104006 (negQ n104006) = castQ (clsL false P104006 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 104006 (-104006) _ rfl
theorem em0 : sub ratR (negQ n104006) zeroQ = castQ (clsL true P104006 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-104006) 0 _ rfl
theorem emn : sub ratR (negQ n104006) n104006 = castQ (clsL true P104006 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-104006) 104006 _ rfl

/-- **The torsion data of E_104006.** -/
def td104006 : TorData n104006 P104006 where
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

theorem chk_104006 : chkL P104006 = true := rfl
theorem pos_104006 : posL P104006 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P104006) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_104006 : ∀ T : Q, sub ratR zeroQ n104006 ≠ ratR.mul T T :=
  nonsq_of P104006 chk_104006 pos_104006 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_104006 : ∀ T : Q, sub ratR n104006 zeroQ ≠ ratR.mul T T :=
  nonsq_of P104006 chk_104006 pos_104006 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_104006 : ∀ T : Q, sub ratR (negQ n104006) zeroQ ≠ ratR.mul T T :=
  nonsq_of P104006 chk_104006 pos_104006 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr104006 : TorRel n104006 P104006 td104006 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n104006 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H104006 : Hyp n104006 P104006 td104006 :=
  ⟨chk_104006, pos_104006, tr104006, n_ne, h0n_104006, hn0_104006, hm0_104006⟩

end Tor104006

#print axioms Tor104006.negQ_n
#print axioms Tor104006.e0n
#print axioms Tor104006.e0m
#print axioms Tor104006.en0
#print axioms Tor104006.enm
#print axioms Tor104006.em0
#print axioms Tor104006.emn
#print axioms Tor104006.chk_104006
#print axioms Tor104006.pos_104006
#print axioms Tor104006.tK_ne'
#print axioms Tor104006.h0n_104006
#print axioms Tor104006.hn0_104006
#print axioms Tor104006.hm0_104006
#print axioms Tor104006.tr104006
#print axioms Tor104006.n_ne
#print axioms Tor104006.H104006
