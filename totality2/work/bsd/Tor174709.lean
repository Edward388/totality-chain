/-
  bsd/Tor174709.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 174709, ps = [2, 17, 43, 239] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td174709, tr174709, h0n_174709, hn0_174709, hm0_174709, H174709
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor174709
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n174709 : Q := nz 174709
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P174709 : List Nat := [2, 17, 43, 239]

theorem negQ_n : negQ n174709 = normQ (-174709) 1 one_pos' := negQ_nz 174709

theorem e0n : sub ratR zeroQ n174709 = castQ (clsL true P174709 tK * (1 * 1)) := cvalI 0 174709 _ rfl
theorem e0m : sub ratR zeroQ (negQ n174709) = castQ (clsL false P174709 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-174709) _ rfl
theorem en0 : sub ratR n174709 zeroQ = castQ (clsL false P174709 tK * (1 * 1)) := cvalI 174709 0 _ rfl
theorem enm : sub ratR n174709 (negQ n174709) = castQ (clsL false P174709 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 174709 (-174709) _ rfl
theorem em0 : sub ratR (negQ n174709) zeroQ = castQ (clsL true P174709 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-174709) 0 _ rfl
theorem emn : sub ratR (negQ n174709) n174709 = castQ (clsL true P174709 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-174709) 174709 _ rfl

/-- **The torsion data of E_174709.** -/
def td174709 : TorData n174709 P174709 where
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

theorem chk_174709 : chkL P174709 = true := rfl
theorem pos_174709 : posL P174709 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P174709) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_174709 : ∀ T : Q, sub ratR zeroQ n174709 ≠ ratR.mul T T :=
  nonsq_of P174709 chk_174709 pos_174709 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_174709 : ∀ T : Q, sub ratR n174709 zeroQ ≠ ratR.mul T T :=
  nonsq_of P174709 chk_174709 pos_174709 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_174709 : ∀ T : Q, sub ratR (negQ n174709) zeroQ ≠ ratR.mul T T :=
  nonsq_of P174709 chk_174709 pos_174709 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr174709 : TorRel n174709 P174709 td174709 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n174709 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H174709 : Hyp n174709 P174709 td174709 :=
  ⟨chk_174709, pos_174709, tr174709, n_ne, h0n_174709, hn0_174709, hm0_174709⟩

end Tor174709

#print axioms Tor174709.negQ_n
#print axioms Tor174709.e0n
#print axioms Tor174709.e0m
#print axioms Tor174709.en0
#print axioms Tor174709.enm
#print axioms Tor174709.em0
#print axioms Tor174709.emn
#print axioms Tor174709.chk_174709
#print axioms Tor174709.pos_174709
#print axioms Tor174709.tK_ne'
#print axioms Tor174709.h0n_174709
#print axioms Tor174709.hn0_174709
#print axioms Tor174709.hm0_174709
#print axioms Tor174709.tr174709
#print axioms Tor174709.n_ne
#print axioms Tor174709.H174709
