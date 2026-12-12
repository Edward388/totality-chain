/-
  bsd/Tor143526.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 143526, ps = [2, 3, 19, 1259] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td143526, tr143526, h0n_143526, hn0_143526, hm0_143526, H143526
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor143526
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n143526 : Q := nz 143526
def tK : List Bool := [true, true, true, true]
def fK : List Bool := [false, true, true, true]
def P143526 : List Nat := [2, 3, 19, 1259]

theorem negQ_n : negQ n143526 = normQ (-143526) 1 one_pos' := negQ_nz 143526

theorem e0n : sub ratR zeroQ n143526 = castQ (clsL true P143526 tK * (1 * 1)) := cvalI 0 143526 _ rfl
theorem e0m : sub ratR zeroQ (negQ n143526) = castQ (clsL false P143526 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-143526) _ rfl
theorem en0 : sub ratR n143526 zeroQ = castQ (clsL false P143526 tK * (1 * 1)) := cvalI 143526 0 _ rfl
theorem enm : sub ratR n143526 (negQ n143526) = castQ (clsL false P143526 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 143526 (-143526) _ rfl
theorem em0 : sub ratR (negQ n143526) zeroQ = castQ (clsL true P143526 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-143526) 0 _ rfl
theorem emn : sub ratR (negQ n143526) n143526 = castQ (clsL true P143526 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-143526) 143526 _ rfl

/-- **The torsion data of E_143526.** -/
def td143526 : TorData n143526 P143526 where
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

theorem chk_143526 : chkL P143526 = true := rfl
theorem pos_143526 : posL P143526 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P143526) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_143526 : ∀ T : Q, sub ratR zeroQ n143526 ≠ ratR.mul T T :=
  nonsq_of P143526 chk_143526 pos_143526 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_143526 : ∀ T : Q, sub ratR n143526 zeroQ ≠ ratR.mul T T :=
  nonsq_of P143526 chk_143526 pos_143526 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_143526 : ∀ T : Q, sub ratR (negQ n143526) zeroQ ≠ ratR.mul T T :=
  nonsq_of P143526 chk_143526 pos_143526 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr143526 : TorRel n143526 P143526 td143526 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n143526 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H143526 : Hyp n143526 P143526 td143526 :=
  ⟨chk_143526, pos_143526, tr143526, n_ne, h0n_143526, hn0_143526, hm0_143526⟩

end Tor143526

#print axioms Tor143526.negQ_n
#print axioms Tor143526.e0n
#print axioms Tor143526.e0m
#print axioms Tor143526.en0
#print axioms Tor143526.enm
#print axioms Tor143526.em0
#print axioms Tor143526.emn
#print axioms Tor143526.chk_143526
#print axioms Tor143526.pos_143526
#print axioms Tor143526.tK_ne'
#print axioms Tor143526.h0n_143526
#print axioms Tor143526.hn0_143526
#print axioms Tor143526.hm0_143526
#print axioms Tor143526.tr143526
#print axioms Tor143526.n_ne
#print axioms Tor143526.H143526
