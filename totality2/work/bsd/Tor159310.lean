/-
  bsd/Tor159310.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 159310, ps = [2, 5, 89, 179] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td159310, tr159310, h0n_159310, hn0_159310, hm0_159310, H159310
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor159310
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n159310 : Q := nz 159310
def tK : List Bool := [true, true, true, true]
def fK : List Bool := [false, true, true, true]
def P159310 : List Nat := [2, 5, 89, 179]

theorem negQ_n : negQ n159310 = normQ (-159310) 1 one_pos' := negQ_nz 159310

theorem e0n : sub ratR zeroQ n159310 = castQ (clsL true P159310 tK * (1 * 1)) := cvalI 0 159310 _ rfl
theorem e0m : sub ratR zeroQ (negQ n159310) = castQ (clsL false P159310 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-159310) _ rfl
theorem en0 : sub ratR n159310 zeroQ = castQ (clsL false P159310 tK * (1 * 1)) := cvalI 159310 0 _ rfl
theorem enm : sub ratR n159310 (negQ n159310) = castQ (clsL false P159310 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 159310 (-159310) _ rfl
theorem em0 : sub ratR (negQ n159310) zeroQ = castQ (clsL true P159310 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-159310) 0 _ rfl
theorem emn : sub ratR (negQ n159310) n159310 = castQ (clsL true P159310 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-159310) 159310 _ rfl

/-- **The torsion data of E_159310.** -/
def td159310 : TorData n159310 P159310 where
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

theorem chk_159310 : chkL P159310 = true := rfl
theorem pos_159310 : posL P159310 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P159310) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_159310 : ∀ T : Q, sub ratR zeroQ n159310 ≠ ratR.mul T T :=
  nonsq_of P159310 chk_159310 pos_159310 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_159310 : ∀ T : Q, sub ratR n159310 zeroQ ≠ ratR.mul T T :=
  nonsq_of P159310 chk_159310 pos_159310 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_159310 : ∀ T : Q, sub ratR (negQ n159310) zeroQ ≠ ratR.mul T T :=
  nonsq_of P159310 chk_159310 pos_159310 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr159310 : TorRel n159310 P159310 td159310 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n159310 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H159310 : Hyp n159310 P159310 td159310 :=
  ⟨chk_159310, pos_159310, tr159310, n_ne, h0n_159310, hn0_159310, hm0_159310⟩

end Tor159310

#print axioms Tor159310.negQ_n
#print axioms Tor159310.e0n
#print axioms Tor159310.e0m
#print axioms Tor159310.en0
#print axioms Tor159310.enm
#print axioms Tor159310.em0
#print axioms Tor159310.emn
#print axioms Tor159310.chk_159310
#print axioms Tor159310.pos_159310
#print axioms Tor159310.tK_ne'
#print axioms Tor159310.h0n_159310
#print axioms Tor159310.hn0_159310
#print axioms Tor159310.hm0_159310
#print axioms Tor159310.tr159310
#print axioms Tor159310.n_ne
#print axioms Tor159310.H159310
