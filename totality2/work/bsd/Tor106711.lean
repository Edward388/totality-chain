/-
  bsd/Tor106711.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 106711, ps = [2, 11, 89, 109] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td106711, tr106711, h0n_106711, hn0_106711, hm0_106711, H106711
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor106711
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n106711 : Q := nz 106711
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P106711 : List Nat := [2, 11, 89, 109]

theorem negQ_n : negQ n106711 = normQ (-106711) 1 one_pos' := negQ_nz 106711

theorem e0n : sub ratR zeroQ n106711 = castQ (clsL true P106711 tK * (1 * 1)) := cvalI 0 106711 _ rfl
theorem e0m : sub ratR zeroQ (negQ n106711) = castQ (clsL false P106711 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-106711) _ rfl
theorem en0 : sub ratR n106711 zeroQ = castQ (clsL false P106711 tK * (1 * 1)) := cvalI 106711 0 _ rfl
theorem enm : sub ratR n106711 (negQ n106711) = castQ (clsL false P106711 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 106711 (-106711) _ rfl
theorem em0 : sub ratR (negQ n106711) zeroQ = castQ (clsL true P106711 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-106711) 0 _ rfl
theorem emn : sub ratR (negQ n106711) n106711 = castQ (clsL true P106711 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-106711) 106711 _ rfl

/-- **The torsion data of E_106711.** -/
def td106711 : TorData n106711 P106711 where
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

theorem chk_106711 : chkL P106711 = true := rfl
theorem pos_106711 : posL P106711 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P106711) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_106711 : ∀ T : Q, sub ratR zeroQ n106711 ≠ ratR.mul T T :=
  nonsq_of P106711 chk_106711 pos_106711 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_106711 : ∀ T : Q, sub ratR n106711 zeroQ ≠ ratR.mul T T :=
  nonsq_of P106711 chk_106711 pos_106711 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_106711 : ∀ T : Q, sub ratR (negQ n106711) zeroQ ≠ ratR.mul T T :=
  nonsq_of P106711 chk_106711 pos_106711 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr106711 : TorRel n106711 P106711 td106711 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n106711 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H106711 : Hyp n106711 P106711 td106711 :=
  ⟨chk_106711, pos_106711, tr106711, n_ne, h0n_106711, hn0_106711, hm0_106711⟩

end Tor106711

#print axioms Tor106711.negQ_n
#print axioms Tor106711.e0n
#print axioms Tor106711.e0m
#print axioms Tor106711.en0
#print axioms Tor106711.enm
#print axioms Tor106711.em0
#print axioms Tor106711.emn
#print axioms Tor106711.chk_106711
#print axioms Tor106711.pos_106711
#print axioms Tor106711.tK_ne'
#print axioms Tor106711.h0n_106711
#print axioms Tor106711.hn0_106711
#print axioms Tor106711.hm0_106711
#print axioms Tor106711.tr106711
#print axioms Tor106711.n_ne
#print axioms Tor106711.H106711
