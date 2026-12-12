/-
  bsd/Tor1254.lean — T39 (goal G289f-4h-5e, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 1254, ps = [2, 3, 11, 19] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td1254, tr1254, h0n_1254, hn0_1254, hm0_1254, H1254
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor1254
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n1254 : Q := nz 1254
def P1254 : List Nat := [2, 3, 11, 19]

theorem negQ_n : negQ n1254 = normQ (-1254) 1 one_pos' := negQ_nz 1254

theorem e0n : sub ratR zeroQ n1254 = castQ (clsL true P1254 tttt * (1 * 1)) := cvalI 0 1254 _ rfl
theorem e0m : sub ratR zeroQ (negQ n1254) = castQ (clsL false P1254 tttt * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-1254) _ rfl
theorem en0 : sub ratR n1254 zeroQ = castQ (clsL false P1254 tttt * (1 * 1)) := cvalI 1254 0 _ rfl
theorem enm : sub ratR n1254 (negQ n1254) = castQ (clsL false P1254 fttt * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 1254 (-1254) _ rfl
theorem em0 : sub ratR (negQ n1254) zeroQ = castQ (clsL true P1254 tttt * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-1254) 0 _ rfl
theorem emn : sub ratR (negQ n1254) n1254 = castQ (clsL true P1254 fttt * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-1254) 1254 _ rfl

/-- **The torsion data of E_1254.** -/
def td1254 : TorData n1254 P1254 where
  k0n := true
  b0n := tttt
  m0n := 1
  k0m := false
  b0m := tttt
  m0m := 1
  kn0 := false
  bn0 := tttt
  mn0 := 1
  knm := false
  bnm := fttt
  mnm := 2
  km0 := true
  bm0 := tttt
  mm0 := 1
  kmn := true
  bmn := fttt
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

theorem chk_1254 : chkL P1254 = true := rfl
theorem pos_1254 : posL P1254 = true := rfl

theorem tttt_ne' (b : List Bool) (h : tttt = b) (h' : b = zL P1254) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_1254 : ∀ T : Q, sub ratR zeroQ n1254 ≠ ratR.mul T T :=
  nonsq_of P1254 chk_1254 pos_1254 true tttt rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_1254 : ∀ T : Q, sub ratR n1254 zeroQ ≠ ratR.mul T T :=
  nonsq_of P1254 chk_1254 pos_1254 false tttt rfl 1 TransStep2.one_ne (fun _ h => tttt_ne' tttt rfl h) _ en0

theorem hm0_1254 : ∀ T : Q, sub ratR (negQ n1254) zeroQ ≠ ratR.mul T T :=
  nonsq_of P1254 chk_1254 pos_1254 true tttt rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr1254 : TorRel n1254 P1254 td1254 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n1254 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H1254 : Hyp n1254 P1254 td1254 :=
  ⟨chk_1254, pos_1254, tr1254, n_ne, h0n_1254, hn0_1254, hm0_1254⟩

end Tor1254

#print axioms Tor1254.negQ_n
#print axioms Tor1254.e0n
#print axioms Tor1254.e0m
#print axioms Tor1254.en0
#print axioms Tor1254.enm
#print axioms Tor1254.em0
#print axioms Tor1254.emn
#print axioms Tor1254.chk_1254
#print axioms Tor1254.pos_1254
#print axioms Tor1254.tttt_ne'
#print axioms Tor1254.h0n_1254
#print axioms Tor1254.hn0_1254
#print axioms Tor1254.hm0_1254
#print axioms Tor1254.tr1254
#print axioms Tor1254.n_ne
#print axioms Tor1254.H1254
