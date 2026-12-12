/-
  bsd/TP58326.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_58326 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV58326    V-membership by Boolean comparison (no decidability instances)
    vtor58326                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor58326, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor58326
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP58326
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor58326 AssembleN PtCertZ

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
  (⟨false, [false, false, false]⟩, ⟨false, [false, false, false]⟩),
  (⟨false, [false, false, false]⟩, ⟨false, [false, false, true]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [false, false, false]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [false, false, true]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [true, true, false]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [true, true, true]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, true, false]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, true, true]⟩),
  (⟨false, [true, false, false]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [true, false, false]⟩, ⟨false, [false, true, true]⟩),
  (⟨false, [true, false, true]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [true, false, true]⟩, ⟨false, [false, true, true]⟩),
  (⟨false, [true, true, false]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [true, true, false]⟩, ⟨false, [true, false, true]⟩),
  (⟨false, [true, true, true]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [true, true, true]⟩, ⟨false, [true, false, true]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [false, false, false]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [false, false, false]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [true, false, false]⟩, ⟨true, [true, false, false]⟩),
  (⟨true, [true, false, false]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [true, false, true]⟩, ⟨true, [true, false, false]⟩),
  (⟨true, [true, false, true]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [true, true, false]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [true, true, false]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [true, true, true]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [true, true, true]⟩, ⟨true, [false, true, true]⟩)]

def inV58326 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor58326 : ∀ s t : Bool, inV58326 (tcA P58326 td58326 s t) (tcB P58326 td58326 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 3 (fun β => allCL 3 (fun β' => beqB (inV58326 (cxor β c) (cxor β' c')) (inV58326 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P58326 β → WF P58326 β' → inV58326 (cxor β c) (cxor β' c') = inV58326 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P58326 _ (allCL_app P58326 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 62658
def tp1 : TP := ⟨PtCert.mkQ (62658) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (5730552) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, false]⟩, ⟨false, [false, true, false]⟩⟩
theorem ok1 : TPok n58326 P58326 inV58326 tp1 :=
  ⟨onE_of_intZ 58326 _ _ rfl, nd_ofZ 58326 _ rfl rfl rfl,
   hc_of_intZ 58326 P58326 _ (PtCert.mkQ (177) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (38) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -57600
def tp2 : TP := ⟨PtCert.mkQ (-57600) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (2201760) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false]⟩, ⟨true, [true, true, false]⟩⟩
theorem ok2 : TPok n58326 P58326 inV58326 tp2 :=
  ⟨onE_of_intZ 58326 _ _ rfl, nd_ofZ 58326 _ rfl rfl rfl,
   hc_of_intZ 58326 P58326 _ (PtCert.mkQ (240) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (139) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -1554486/961
def tp3 : TP := ⟨PtCert.mkQ (-1554486) 961 (Nat.succ_pos 960) (-7) (11323) rfl, PtCert.mkQ (69857318160) 29791 (Nat.succ_pos 29790) (-10966) (25714321471) rfl, ⟨true, [true, true, false]⟩, ⟨true, [false, true, false]⟩⟩
theorem ok3 : TPok n58326 P58326 inV58326 tp3 :=
  ⟨onE_of_intZ 58326 _ _ rfl, nd_ofZ 58326 _ rfl rfl rfl,
   hc_of_intZ 58326 P58326 _ (PtCert.mkQ (509) 31 (Nat.succ_pos 30) (12) (-197) rfl) (PtCert.mkQ (4382) 31 (Nat.succ_pos 30) (-14) (1979) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 588042732/361
def tp4 : TP := ⟨PtCert.mkQ (588042732) 361 (Nat.succ_pos 360) (17) (-27691763) rfl, PtCert.mkQ (-14250652414164) 6859 (Nat.succ_pos 6858) (767) (-1593563260193) rfl, ⟨false, [false, true, true]⟩, ⟨false, [true, true, false]⟩⟩
theorem ok4 : TPok n58326 P58326 inV58326 tp4 :=
  ⟨onE_of_intZ 58326 _ _ rfl, nd_ofZ 58326 _ rfl rfl rfl,
   hc_of_intZ 58326 P58326 _ (PtCert.mkQ (142) 19 (Nat.succ_pos 18) (-2) (15) rfl) (PtCert.mkQ (9721) 19 (Nat.succ_pos 18) (8) (-4093) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP58326

#print axioms TP58326.beqB_eq
#print axioms TP58326.vtor58326
#print axioms TP58326.inv_of_chk
#print axioms TP58326.ne_ofNat
#print axioms TP58326.ok1
#print axioms TP58326.ok2
#print axioms TP58326.ok3
#print axioms TP58326.ok4
