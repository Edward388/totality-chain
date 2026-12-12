/-
  bsd/TP150854.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_150854 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV150854    V-membership by Boolean comparison (no decidability instances)
    vtor150854                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor150854, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor150854
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP150854
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor150854 AssembleN PtCertZ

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

def inV150854 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor150854 : ∀ s t : Bool, inV150854 (tcA P150854 td150854 s t) (tcB P150854 td150854 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 3 (fun β => allCL 3 (fun β' => beqB (inV150854 (cxor β c) (cxor β' c')) (inV150854 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P150854 β → WF P150854 β' → inV150854 (cxor β c) (cxor β' c') = inV150854 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P150854 _ (allCL_app P150854 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -1514051/25
def tp1 : TP := ⟨PtCert.mkQ (-1514051) 25 (Nat.succ_pos 24) (1) (-60562) rfl, PtCert.mkQ (4250145207) 125 (Nat.succ_pos 124) (-32) (1088037173) rfl, ⟨true, [false, true, false]⟩, ⟨true, [false, false, false]⟩⟩
theorem ok1 : TPok n150854 P150854 inV150854 tp1 :=
  ⟨onE_of_intZ 150854 _ _ rfl, nd_ofZ 150854 _ rfl rfl rfl,
   hc_of_intZ 150854 P150854 _ (PtCert.mkQ (371) 5 (Nat.succ_pos 4) (1) (-74) rfl) (PtCert.mkQ (2299) 5 (Nat.succ_pos 4) (-1) (460) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -4648336/841
def tp2 : TP := ⟨PtCert.mkQ (-4648336) 841 (Nat.succ_pos 840) (-339) (1873705) rfl, PtCert.mkQ (273344212680) 24389 (Nat.succ_pos 24388) (10068) (-112838965651) rfl, ⟨true, [false, false, false]⟩, ⟨true, [true, true, false]⟩⟩
theorem ok2 : TPok n150854 P150854 inV150854 tp2 :=
  ⟨onE_of_intZ 150854 _ _ rfl, nd_ofZ 150854 _ rfl rfl rfl,
   hc_of_intZ 150854 P150854 _ (PtCert.mkQ (2156) 29 (Nat.succ_pos 28) (3) (-223) rfl) (PtCert.mkQ (2445) 29 (Nat.succ_pos 28) (13) (-1096) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -11309958/529
def tp3 : TP := ⟨PtCert.mkQ (-11309958) 529 (Nat.succ_pos 528) (-128) (2736625) rfl, PtCert.mkQ (265666591344) 12167 (Nat.succ_pos 12166) (-5833) (127363625159) rfl, ⟨true, [true, true, false]⟩, ⟨true, [false, true, false]⟩⟩
theorem ok3 : TPok n150854 P150854 inV150854 tp3 :=
  ⟨onE_of_intZ 150854 _ _ rfl, nd_ofZ 150854 _ rfl rfl rfl,
   hc_of_intZ 150854 P150854 _ (PtCert.mkQ (717) 23 (Nat.succ_pos 22) (6) (-187) rfl) (PtCert.mkQ (2878) 23 (Nat.succ_pos 22) (8) (-1001) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -2814236226/43681
def tp4 : TP := ⟨PtCert.mkQ (-2814236226) 43681 (Nat.succ_pos 43680) (-199) (12820975) rfl, PtCert.mkQ (-316082463771480) 9129329 (Nat.succ_pos 9129328) (1903032) (-65888198705071) rfl, ⟨true, [true, false, true]⟩, ⟨true, [true, false, false]⟩⟩
theorem ok4 : TPok n150854 P150854 inV150854 tp4 :=
  ⟨onE_of_intZ 150854 _ _ rfl, nd_ofZ 150854 _ rfl rfl rfl,
   hc_of_intZ 150854 P150854 _ (PtCert.mkQ (453) 209 (Nat.succ_pos 208) (6) (-13) rfl) (PtCert.mkQ (68570) 209 (Nat.succ_pos 208) (-58) (19029) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP150854

#print axioms TP150854.beqB_eq
#print axioms TP150854.vtor150854
#print axioms TP150854.inv_of_chk
#print axioms TP150854.ne_ofNat
#print axioms TP150854.ok1
#print axioms TP150854.ok2
#print axioms TP150854.ok3
#print axioms TP150854.ok4
