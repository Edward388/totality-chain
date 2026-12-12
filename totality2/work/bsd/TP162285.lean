/-
  bsd/TP162285.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_162285 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV162285    V-membership by Boolean comparison (no decidability instances)
    vtor162285                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor162285, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor162285
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP162285
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor162285 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [false, false, false, false, false]⟩),
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [false, false, false, false, true]⟩),
  (⟨false, [false, false, false, false, true]⟩, ⟨false, [true, false, true, false, false]⟩),
  (⟨false, [false, false, false, false, true]⟩, ⟨false, [true, false, true, false, true]⟩),
  (⟨false, [false, false, false, true, false]⟩, ⟨false, [false, false, false, true, false]⟩),
  (⟨false, [false, false, false, true, false]⟩, ⟨false, [false, false, false, true, true]⟩),
  (⟨false, [false, false, false, true, true]⟩, ⟨false, [true, false, true, true, false]⟩),
  (⟨false, [false, false, false, true, true]⟩, ⟨false, [true, false, true, true, true]⟩),
  (⟨false, [false, true, true, false, false]⟩, ⟨false, [false, false, true, true, false]⟩),
  (⟨false, [false, true, true, false, false]⟩, ⟨false, [false, false, true, true, true]⟩),
  (⟨false, [false, true, true, false, true]⟩, ⟨false, [true, false, false, true, false]⟩),
  (⟨false, [false, true, true, false, true]⟩, ⟨false, [true, false, false, true, true]⟩),
  (⟨false, [false, true, true, true, false]⟩, ⟨false, [false, false, true, false, false]⟩),
  (⟨false, [false, true, true, true, false]⟩, ⟨false, [false, false, true, false, true]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, false, false, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, true, true, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, false, false, false, true]⟩, ⟨true, [true, true, false, true, false]⟩),
  (⟨true, [false, false, false, false, true]⟩, ⟨true, [true, true, false, true, true]⟩),
  (⟨true, [false, false, false, true, false]⟩, ⟨true, [false, true, true, false, false]⟩),
  (⟨true, [false, false, false, true, false]⟩, ⟨true, [false, true, true, false, true]⟩),
  (⟨true, [false, false, false, true, true]⟩, ⟨true, [true, true, false, false, false]⟩),
  (⟨true, [false, false, false, true, true]⟩, ⟨true, [true, true, false, false, true]⟩),
  (⟨true, [false, true, true, false, false]⟩, ⟨true, [false, true, false, false, false]⟩),
  (⟨true, [false, true, true, false, false]⟩, ⟨true, [false, true, false, false, true]⟩),
  (⟨true, [false, true, true, false, true]⟩, ⟨true, [true, true, true, false, false]⟩),
  (⟨true, [false, true, true, false, true]⟩, ⟨true, [true, true, true, false, true]⟩),
  (⟨true, [false, true, true, true, false]⟩, ⟨true, [false, true, false, true, false]⟩),
  (⟨true, [false, true, true, true, false]⟩, ⟨true, [false, true, false, true, true]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, true, true, false]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, true, true, true]⟩)]

def inV162285 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor162285 : ∀ s t : Bool, inV162285 (tcA P162285 td162285 s t) (tcB P162285 td162285 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV162285 (cxor β c) (cxor β' c')) (inV162285 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P162285 β → WF P162285 β' → inV162285 (cxor β c) (cxor β' c') = inV162285 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P162285 _ (allCL_app P162285 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 230640
def tp1 : TP := ⟨PtCert.mkQ (230640) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (78705900) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, true, false, false]⟩, ⟨false, [false, false, true, true, false]⟩⟩
theorem ok1 : TPok n162285 P162285 inV162285 tp1 :=
  ⟨onE_of_intZ 162285 _ _ rfl, nd_ofZ 162285 _ rfl rfl rfl,
   hc_of_intZ 162285 P162285 _ (PtCert.mkQ (124) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (21) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -119040
def tp2 : TP := ⟨PtCert.mkQ (-119040) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-38055600) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, true, true, false]⟩, ⟨true, [false, true, false, true, false]⟩⟩
theorem ok2 : TPok n162285 P162285 inV162285 tp2 :=
  ⟨onE_of_intZ 162285 _ _ rfl, nd_ofZ 162285 _ rfl rfl rfl,
   hc_of_intZ 162285 P162285 _ (PtCert.mkQ (16) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (55) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 1055725
def tp3 : TP := ⟨PtCert.mkQ (1055725) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (1071848800) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, false, false, true]⟩, ⟨false, [true, false, true, false, true]⟩⟩
theorem ok3 : TPok n162285 P162285 inV162285 tp3 :=
  ⟨onE_of_intZ 162285 _ _ rfl, nd_ofZ 162285 _ rfl rfl rfl,
   hc_of_intZ 162285 P162285 _ (PtCert.mkQ (55) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (16) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -1827015/16
def tp4 : TP := ⟨PtCert.mkQ (-1827015) 16 (Nat.succ_pos 15) (7) (-799319) rfl, PtCert.mkQ (2493875475) 64 (Nat.succ_pos 63) (27) (-1052103716) rfl, ⟨true, [false, true, true, false, false]⟩, ⟨true, [false, true, false, false, true]⟩⟩
theorem ok4 : TPok n162285 P162285 inV162285 tp4 :=
  ⟨onE_of_intZ 162285 _ _ rfl, nd_ofZ 162285 _ rfl rfl rfl,
   hc_of_intZ 162285 P162285 _ (PtCert.mkQ (349) 4 (Nat.succ_pos 3) (1) (-87) rfl) (PtCert.mkQ (65) 4 (Nat.succ_pos 3) (1) (-16) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP162285

#print axioms TP162285.beqB_eq
#print axioms TP162285.vtor162285
#print axioms TP162285.inv_of_chk
#print axioms TP162285.ne_ofNat
#print axioms TP162285.ok1
#print axioms TP162285.ok2
#print axioms TP162285.ok3
#print axioms TP162285.ok4
