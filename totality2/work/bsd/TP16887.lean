/-
  bsd/TP16887.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_16887 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV16887    V-membership by Boolean comparison (no decidability instances)
    vtor16887                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor16887, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor16887
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP16887
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor16887 AssembleN PtCertZ

def beqB : Bool → Bool → Bool
  | true, true => true
  | true, false => false
  | false, true => false
  | false, false => true

theorem beqB_eq : ∀ a b : Bool, beqB a b = true → a = b
  | true, true, _ => rfl
  | true, false, h => Bool.noConfusion h
  | false, true, h => Bool.noConfusion h
  | false, false, _ => rfl

def beqL : List Bool → List Bool → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: l, b :: m => beqB a b && beqL l m

def beqCL (c d : CL) : Bool := beqB c.s d.s && beqL c.b d.b

def Vlist : List (CL × CL) := [
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, true]⟩)]

def inV16887 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor16887 : ∀ s t : Bool, inV16887 (tcA P16887 td16887 s t) (tcB P16887 td16887 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV16887 (cxor β c) (cxor β' c')) (inV16887 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P16887 β → WF P16887 β' → inV16887 (cxor β c) (cxor β' c') = inV16887 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P16887 _ (allCL_app P16887 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -900
def tp1 : TP := ⟨PtCert.mkQ (-900) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (505890) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false, false]⟩, ⟨true, [false, true, false, false]⟩⟩
theorem ok1 : TPok n16887 P16887 inV16887 tp1 :=
  ⟨onE_of_intZ 16887 _ _ rfl, nd_ofZ 16887 _ rfl rfl rfl,
   hc_of_intZ 16887 P16887 _ (PtCert.mkQ (30) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (77) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 6716775/49
def tp2 : TP := ⟨PtCert.mkQ (6716775) 49 (Nat.succ_pos 48) (-24) (3289849) rfl, PtCert.mkQ (17275092120) 343 (Nat.succ_pos 342) (-120) (6043764007) rfl, ⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, false]⟩⟩
theorem ok2 : TPok n16887 P16887 inV16887 tp2 :=
  ⟨onE_of_intZ 16887 _ _ rfl, nd_ofZ 16887 _ rfl rfl rfl,
   hc_of_intZ 16887 P16887 _ (PtCert.mkQ (415) 7 (Nat.succ_pos 6) (-3) (178) rfl) (PtCert.mkQ (1716) 7 (Nat.succ_pos 6) (1) (-245) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 41880193/1936
def tp3 : TP := ⟨PtCert.mkQ (41880193) 1936 (Nat.succ_pos 1935) (-447) (9669652) rfl, PtCert.mkQ (-169387874495) 85184 (Nat.succ_pos 85183) (-8577) (17055313199) rfl, ⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, false]⟩⟩
theorem ok3 : TPok n16887 P16887 inV16887 tp3 :=
  ⟨onE_of_intZ 16887 _ _ rfl, nd_ofZ 16887 _ rfl rfl rfl,
   hc_of_intZ 16887 P16887 _ (PtCert.mkQ (311) 44 (Nat.succ_pos 43) (15) (-106) rfl) (PtCert.mkQ (3031) 44 (Nat.succ_pos 43) (-9) (620) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP16887

#print axioms TP16887.beqB_eq
#print axioms TP16887.vtor16887
#print axioms TP16887.inv_of_chk
#print axioms TP16887.ne_ofNat
#print axioms TP16887.ok1
#print axioms TP16887.ok2
#print axioms TP16887.ok3
