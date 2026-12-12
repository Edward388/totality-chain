/-
  bsd/TP69509.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_69509 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV69509    V-membership by Boolean comparison (no decidability instances)
    vtor69509                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor69509, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor69509
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP69509
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor69509 AssembleN PtCertZ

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
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, true]⟩)]

def inV69509 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor69509 : ∀ s t : Bool, inV69509 (tcA P69509 td69509 s t) (tcB P69509 td69509 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV69509 (cxor β c) (cxor β' c')) (inV69509 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P69509 β → WF P69509 β' → inV69509 (cxor β c) (cxor β' c') = inV69509 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P69509 _ (allCL_app P69509 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -15059
def tp1 : TP := ⟨PtCert.mkQ (-15059) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (8327220) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, false, false]⟩, ⟨true, [true, true, false, false]⟩⟩
theorem ok1 : TPok n69509 P69509 inV69509 tp1 :=
  ⟨onE_of_intZ 69509 _ _ rfl, nd_ofZ 69509 _ rfl rfl rfl,
   hc_of_intZ 69509 P69509 _ (PtCert.mkQ (37) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (62) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 177500
def tp2 : TP := ⟨PtCert.mkQ (177500) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (68809650) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, true, false]⟩, ⟨false, [false, false, true, false]⟩⟩
theorem ok2 : TPok n69509 P69509 inV69509 tp2 :=
  ⟨onE_of_intZ 69509 _ _ rfl, nd_ofZ 69509 _ rfl rfl rfl,
   hc_of_intZ 69509 P69509 _ (PtCert.mkQ (50) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (39) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -1489059/49
def tp3 : TP := ⟨PtCert.mkQ (-1489059) 49 (Nat.succ_pos 48) (24) (-729335) rfl, PtCert.mkQ (-3737919900) 343 (Nat.succ_pos 342) (-125) (1362215707) rfl, ⟨true, [false, true, false, true]⟩, ⟨true, [true, true, false, true]⟩⟩
theorem ok3 : TPok n69509 P69509 inV69509 tp3 :=
  ⟨onE_of_intZ 69509 _ _ rfl, nd_ofZ 69509 _ rfl rfl rfl,
   hc_of_intZ 69509 P69509 _ (PtCert.mkQ (39) 7 (Nat.succ_pos 6) (2) (-11) rfl) (PtCert.mkQ (50) 7 (Nat.succ_pos 6) (1) (-7) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 439227371/1369
def tp4 : TP := ⟨PtCert.mkQ (439227371) 1369 (Nat.succ_pos 1368) (-147) (47163202) rfl, PtCert.mkQ (8986592010660) 50653 (Nat.succ_pos 50652) (7066) (-1253612997203) rfl, ⟨false, [false, true, false, false]⟩, ⟨false, [true, false, true, true]⟩⟩
theorem ok4 : TPok n69509 P69509 inV69509 tp4 :=
  ⟨onE_of_intZ 69509 _ _ rfl, nd_ofZ 69509 _ rfl rfl rfl,
   hc_of_intZ 69509 P69509 _ (PtCert.mkQ (6319) 37 (Nat.succ_pos 36) (-14) (2391) rfl) (PtCert.mkQ (165) 37 (Nat.succ_pos 36) (-13) (58) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP69509

#print axioms TP69509.beqB_eq
#print axioms TP69509.vtor69509
#print axioms TP69509.inv_of_chk
#print axioms TP69509.ne_ofNat
#print axioms TP69509.ok1
#print axioms TP69509.ok2
#print axioms TP69509.ok3
#print axioms TP69509.ok4
