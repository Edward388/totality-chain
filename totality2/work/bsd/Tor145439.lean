/-
  bsd/Tor145439.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 145439, ps = [2, 7, 79, 263] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td145439, tr145439, h0n_145439, hn0_145439, hm0_145439, H145439
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor145439
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n145439 : Q := nz 145439
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P145439 : List Nat := [2, 7, 79, 263]

theorem negQ_n : negQ n145439 = normQ (-145439) 1 one_pos' := negQ_nz 145439

theorem e0n : sub ratR zeroQ n145439 = castQ (clsL true P145439 tK * (1 * 1)) := cvalI 0 145439 _ rfl
theorem e0m : sub ratR zeroQ (negQ n145439) = castQ (clsL false P145439 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-145439) _ rfl
theorem en0 : sub ratR n145439 zeroQ = castQ (clsL false P145439 tK * (1 * 1)) := cvalI 145439 0 _ rfl
theorem enm : sub ratR n145439 (negQ n145439) = castQ (clsL false P145439 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 145439 (-145439) _ rfl
theorem em0 : sub ratR (negQ n145439) zeroQ = castQ (clsL true P145439 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-145439) 0 _ rfl
theorem emn : sub ratR (negQ n145439) n145439 = castQ (clsL true P145439 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-145439) 145439 _ rfl

/-- **The torsion data of E_145439.** -/
def td145439 : TorData n145439 P145439 where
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

theorem chk_145439 : chkL P145439 = true := rfl
theorem pos_145439 : posL P145439 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P145439) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_145439 : ∀ T : Q, sub ratR zeroQ n145439 ≠ ratR.mul T T :=
  nonsq_of P145439 chk_145439 pos_145439 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_145439 : ∀ T : Q, sub ratR n145439 zeroQ ≠ ratR.mul T T :=
  nonsq_of P145439 chk_145439 pos_145439 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_145439 : ∀ T : Q, sub ratR (negQ n145439) zeroQ ≠ ratR.mul T T :=
  nonsq_of P145439 chk_145439 pos_145439 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr145439 : TorRel n145439 P145439 td145439 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n145439 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H145439 : Hyp n145439 P145439 td145439 :=
  ⟨chk_145439, pos_145439, tr145439, n_ne, h0n_145439, hn0_145439, hm0_145439⟩

end Tor145439

#print axioms Tor145439.negQ_n
#print axioms Tor145439.e0n
#print axioms Tor145439.e0m
#print axioms Tor145439.en0
#print axioms Tor145439.enm
#print axioms Tor145439.em0
#print axioms Tor145439.emn
#print axioms Tor145439.chk_145439
#print axioms Tor145439.pos_145439
#print axioms Tor145439.tK_ne'
#print axioms Tor145439.h0n_145439
#print axioms Tor145439.hn0_145439
#print axioms Tor145439.hm0_145439
#print axioms Tor145439.tr145439
#print axioms Tor145439.n_ne
#print axioms Tor145439.H145439
