/-
  bsd/Tor60229.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 60229, ps = [2, 13, 41, 113] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td60229, tr60229, h0n_60229, hn0_60229, hm0_60229, H60229
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor60229
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n60229 : Q := nz 60229
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P60229 : List Nat := [2, 13, 41, 113]

theorem negQ_n : negQ n60229 = normQ (-60229) 1 one_pos' := negQ_nz 60229

theorem e0n : sub ratR zeroQ n60229 = castQ (clsL true P60229 tK * (1 * 1)) := cvalI 0 60229 _ rfl
theorem e0m : sub ratR zeroQ (negQ n60229) = castQ (clsL false P60229 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-60229) _ rfl
theorem en0 : sub ratR n60229 zeroQ = castQ (clsL false P60229 tK * (1 * 1)) := cvalI 60229 0 _ rfl
theorem enm : sub ratR n60229 (negQ n60229) = castQ (clsL false P60229 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 60229 (-60229) _ rfl
theorem em0 : sub ratR (negQ n60229) zeroQ = castQ (clsL true P60229 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-60229) 0 _ rfl
theorem emn : sub ratR (negQ n60229) n60229 = castQ (clsL true P60229 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-60229) 60229 _ rfl

/-- **The torsion data of E_60229.** -/
def td60229 : TorData n60229 P60229 where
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

theorem chk_60229 : chkL P60229 = true := rfl
theorem pos_60229 : posL P60229 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P60229) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_60229 : ∀ T : Q, sub ratR zeroQ n60229 ≠ ratR.mul T T :=
  nonsq_of P60229 chk_60229 pos_60229 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_60229 : ∀ T : Q, sub ratR n60229 zeroQ ≠ ratR.mul T T :=
  nonsq_of P60229 chk_60229 pos_60229 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_60229 : ∀ T : Q, sub ratR (negQ n60229) zeroQ ≠ ratR.mul T T :=
  nonsq_of P60229 chk_60229 pos_60229 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr60229 : TorRel n60229 P60229 td60229 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n60229 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H60229 : Hyp n60229 P60229 td60229 :=
  ⟨chk_60229, pos_60229, tr60229, n_ne, h0n_60229, hn0_60229, hm0_60229⟩

end Tor60229

#print axioms Tor60229.negQ_n
#print axioms Tor60229.e0n
#print axioms Tor60229.e0m
#print axioms Tor60229.en0
#print axioms Tor60229.enm
#print axioms Tor60229.em0
#print axioms Tor60229.emn
#print axioms Tor60229.chk_60229
#print axioms Tor60229.pos_60229
#print axioms Tor60229.tK_ne'
#print axioms Tor60229.h0n_60229
#print axioms Tor60229.hn0_60229
#print axioms Tor60229.hm0_60229
#print axioms Tor60229.tr60229
#print axioms Tor60229.n_ne
#print axioms Tor60229.H60229
