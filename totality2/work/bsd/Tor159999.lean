/-
  bsd/Tor159999.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 159999, ps = [2, 3, 7, 19, 401] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td159999, tr159999, h0n_159999, hn0_159999, hm0_159999, H159999
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor159999
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n159999 : Q := nz 159999
def tK : List Bool := [false, true, true, true, true]
def fK : List Bool := [true, true, true, true, true]
def P159999 : List Nat := [2, 3, 7, 19, 401]

theorem negQ_n : negQ n159999 = normQ (-159999) 1 one_pos' := negQ_nz 159999

theorem e0n : sub ratR zeroQ n159999 = castQ (clsL true P159999 tK * (1 * 1)) := cvalI 0 159999 _ rfl
theorem e0m : sub ratR zeroQ (negQ n159999) = castQ (clsL false P159999 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-159999) _ rfl
theorem en0 : sub ratR n159999 zeroQ = castQ (clsL false P159999 tK * (1 * 1)) := cvalI 159999 0 _ rfl
theorem enm : sub ratR n159999 (negQ n159999) = castQ (clsL false P159999 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 159999 (-159999) _ rfl
theorem em0 : sub ratR (negQ n159999) zeroQ = castQ (clsL true P159999 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-159999) 0 _ rfl
theorem emn : sub ratR (negQ n159999) n159999 = castQ (clsL true P159999 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-159999) 159999 _ rfl

/-- **The torsion data of E_159999.** -/
def td159999 : TorData n159999 P159999 where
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

theorem chk_159999 : chkL P159999 = true := rfl
theorem pos_159999 : posL P159999 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P159999) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_159999 : ∀ T : Q, sub ratR zeroQ n159999 ≠ ratR.mul T T :=
  nonsq_of P159999 chk_159999 pos_159999 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_159999 : ∀ T : Q, sub ratR n159999 zeroQ ≠ ratR.mul T T :=
  nonsq_of P159999 chk_159999 pos_159999 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_159999 : ∀ T : Q, sub ratR (negQ n159999) zeroQ ≠ ratR.mul T T :=
  nonsq_of P159999 chk_159999 pos_159999 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr159999 : TorRel n159999 P159999 td159999 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n159999 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H159999 : Hyp n159999 P159999 td159999 :=
  ⟨chk_159999, pos_159999, tr159999, n_ne, h0n_159999, hn0_159999, hm0_159999⟩

end Tor159999

#print axioms Tor159999.negQ_n
#print axioms Tor159999.e0n
#print axioms Tor159999.e0m
#print axioms Tor159999.en0
#print axioms Tor159999.enm
#print axioms Tor159999.em0
#print axioms Tor159999.emn
#print axioms Tor159999.chk_159999
#print axioms Tor159999.pos_159999
#print axioms Tor159999.tK_ne'
#print axioms Tor159999.h0n_159999
#print axioms Tor159999.hn0_159999
#print axioms Tor159999.hm0_159999
#print axioms Tor159999.tr159999
#print axioms Tor159999.n_ne
#print axioms Tor159999.H159999
