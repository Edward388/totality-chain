/-
  bsd/Tor32893.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 32893, ps = [2, 7, 37, 127] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td32893, tr32893, h0n_32893, hn0_32893, hm0_32893, H32893
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor32893
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n32893 : Q := nz 32893
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P32893 : List Nat := [2, 7, 37, 127]

theorem negQ_n : negQ n32893 = normQ (-32893) 1 one_pos' := negQ_nz 32893

theorem e0n : sub ratR zeroQ n32893 = castQ (clsL true P32893 tK * (1 * 1)) := cvalI 0 32893 _ rfl
theorem e0m : sub ratR zeroQ (negQ n32893) = castQ (clsL false P32893 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-32893) _ rfl
theorem en0 : sub ratR n32893 zeroQ = castQ (clsL false P32893 tK * (1 * 1)) := cvalI 32893 0 _ rfl
theorem enm : sub ratR n32893 (negQ n32893) = castQ (clsL false P32893 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 32893 (-32893) _ rfl
theorem em0 : sub ratR (negQ n32893) zeroQ = castQ (clsL true P32893 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-32893) 0 _ rfl
theorem emn : sub ratR (negQ n32893) n32893 = castQ (clsL true P32893 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-32893) 32893 _ rfl

/-- **The torsion data of E_32893.** -/
def td32893 : TorData n32893 P32893 where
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

theorem chk_32893 : chkL P32893 = true := rfl
theorem pos_32893 : posL P32893 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P32893) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_32893 : ∀ T : Q, sub ratR zeroQ n32893 ≠ ratR.mul T T :=
  nonsq_of P32893 chk_32893 pos_32893 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_32893 : ∀ T : Q, sub ratR n32893 zeroQ ≠ ratR.mul T T :=
  nonsq_of P32893 chk_32893 pos_32893 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_32893 : ∀ T : Q, sub ratR (negQ n32893) zeroQ ≠ ratR.mul T T :=
  nonsq_of P32893 chk_32893 pos_32893 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr32893 : TorRel n32893 P32893 td32893 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n32893 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H32893 : Hyp n32893 P32893 td32893 :=
  ⟨chk_32893, pos_32893, tr32893, n_ne, h0n_32893, hn0_32893, hm0_32893⟩

end Tor32893

#print axioms Tor32893.negQ_n
#print axioms Tor32893.e0n
#print axioms Tor32893.e0m
#print axioms Tor32893.en0
#print axioms Tor32893.enm
#print axioms Tor32893.em0
#print axioms Tor32893.emn
#print axioms Tor32893.chk_32893
#print axioms Tor32893.pos_32893
#print axioms Tor32893.tK_ne'
#print axioms Tor32893.h0n_32893
#print axioms Tor32893.hn0_32893
#print axioms Tor32893.hm0_32893
#print axioms Tor32893.tr32893
#print axioms Tor32893.n_ne
#print axioms Tor32893.H32893
