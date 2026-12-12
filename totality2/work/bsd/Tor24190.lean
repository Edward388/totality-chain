/-
  bsd/Tor24190.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 24190, ps = [2, 5, 41, 59] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td24190, tr24190, h0n_24190, hn0_24190, hm0_24190, H24190
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor24190
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n24190 : Q := nz 24190
def tK : List Bool := [true, true, true, true]
def fK : List Bool := [false, true, true, true]
def P24190 : List Nat := [2, 5, 41, 59]

theorem negQ_n : negQ n24190 = normQ (-24190) 1 one_pos' := negQ_nz 24190

theorem e0n : sub ratR zeroQ n24190 = castQ (clsL true P24190 tK * (1 * 1)) := cvalI 0 24190 _ rfl
theorem e0m : sub ratR zeroQ (negQ n24190) = castQ (clsL false P24190 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-24190) _ rfl
theorem en0 : sub ratR n24190 zeroQ = castQ (clsL false P24190 tK * (1 * 1)) := cvalI 24190 0 _ rfl
theorem enm : sub ratR n24190 (negQ n24190) = castQ (clsL false P24190 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 24190 (-24190) _ rfl
theorem em0 : sub ratR (negQ n24190) zeroQ = castQ (clsL true P24190 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-24190) 0 _ rfl
theorem emn : sub ratR (negQ n24190) n24190 = castQ (clsL true P24190 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-24190) 24190 _ rfl

/-- **The torsion data of E_24190.** -/
def td24190 : TorData n24190 P24190 where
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

theorem chk_24190 : chkL P24190 = true := rfl
theorem pos_24190 : posL P24190 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P24190) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_24190 : ∀ T : Q, sub ratR zeroQ n24190 ≠ ratR.mul T T :=
  nonsq_of P24190 chk_24190 pos_24190 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_24190 : ∀ T : Q, sub ratR n24190 zeroQ ≠ ratR.mul T T :=
  nonsq_of P24190 chk_24190 pos_24190 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_24190 : ∀ T : Q, sub ratR (negQ n24190) zeroQ ≠ ratR.mul T T :=
  nonsq_of P24190 chk_24190 pos_24190 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr24190 : TorRel n24190 P24190 td24190 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n24190 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H24190 : Hyp n24190 P24190 td24190 :=
  ⟨chk_24190, pos_24190, tr24190, n_ne, h0n_24190, hn0_24190, hm0_24190⟩

end Tor24190

#print axioms Tor24190.negQ_n
#print axioms Tor24190.e0n
#print axioms Tor24190.e0m
#print axioms Tor24190.en0
#print axioms Tor24190.enm
#print axioms Tor24190.em0
#print axioms Tor24190.emn
#print axioms Tor24190.chk_24190
#print axioms Tor24190.pos_24190
#print axioms Tor24190.tK_ne'
#print axioms Tor24190.h0n_24190
#print axioms Tor24190.hn0_24190
#print axioms Tor24190.hm0_24190
#print axioms Tor24190.tr24190
#print axioms Tor24190.n_ne
#print axioms Tor24190.H24190
