/-
  bsd/Tor143021.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 143021, ps = [2, 17, 47, 179] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td143021, tr143021, h0n_143021, hn0_143021, hm0_143021, H143021
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor143021
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n143021 : Q := nz 143021
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P143021 : List Nat := [2, 17, 47, 179]

theorem negQ_n : negQ n143021 = normQ (-143021) 1 one_pos' := negQ_nz 143021

theorem e0n : sub ratR zeroQ n143021 = castQ (clsL true P143021 tK * (1 * 1)) := cvalI 0 143021 _ rfl
theorem e0m : sub ratR zeroQ (negQ n143021) = castQ (clsL false P143021 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-143021) _ rfl
theorem en0 : sub ratR n143021 zeroQ = castQ (clsL false P143021 tK * (1 * 1)) := cvalI 143021 0 _ rfl
theorem enm : sub ratR n143021 (negQ n143021) = castQ (clsL false P143021 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 143021 (-143021) _ rfl
theorem em0 : sub ratR (negQ n143021) zeroQ = castQ (clsL true P143021 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-143021) 0 _ rfl
theorem emn : sub ratR (negQ n143021) n143021 = castQ (clsL true P143021 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-143021) 143021 _ rfl

/-- **The torsion data of E_143021.** -/
def td143021 : TorData n143021 P143021 where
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

theorem chk_143021 : chkL P143021 = true := rfl
theorem pos_143021 : posL P143021 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P143021) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_143021 : ∀ T : Q, sub ratR zeroQ n143021 ≠ ratR.mul T T :=
  nonsq_of P143021 chk_143021 pos_143021 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_143021 : ∀ T : Q, sub ratR n143021 zeroQ ≠ ratR.mul T T :=
  nonsq_of P143021 chk_143021 pos_143021 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_143021 : ∀ T : Q, sub ratR (negQ n143021) zeroQ ≠ ratR.mul T T :=
  nonsq_of P143021 chk_143021 pos_143021 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr143021 : TorRel n143021 P143021 td143021 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n143021 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H143021 : Hyp n143021 P143021 td143021 :=
  ⟨chk_143021, pos_143021, tr143021, n_ne, h0n_143021, hn0_143021, hm0_143021⟩

end Tor143021

#print axioms Tor143021.negQ_n
#print axioms Tor143021.e0n
#print axioms Tor143021.e0m
#print axioms Tor143021.en0
#print axioms Tor143021.enm
#print axioms Tor143021.em0
#print axioms Tor143021.emn
#print axioms Tor143021.chk_143021
#print axioms Tor143021.pos_143021
#print axioms Tor143021.tK_ne'
#print axioms Tor143021.h0n_143021
#print axioms Tor143021.hn0_143021
#print axioms Tor143021.hm0_143021
#print axioms Tor143021.tr143021
#print axioms Tor143021.n_ne
#print axioms Tor143021.H143021
