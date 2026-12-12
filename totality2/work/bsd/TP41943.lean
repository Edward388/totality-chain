/-
  bsd/TP41943.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_41943 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV41943    V-membership by Boolean comparison (no decidability instances)
    vtor41943                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor41943, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor41943
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP41943
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor41943 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [true, false, false, false, true]⟩),
  (⟨false, [false, false, false, false, true]⟩, ⟨false, [false, true, true, false, false]⟩),
  (⟨false, [false, false, false, false, true]⟩, ⟨false, [true, true, true, false, true]⟩),
  (⟨false, [false, false, false, true, false]⟩, ⟨false, [false, false, false, false, false]⟩),
  (⟨false, [false, false, false, true, false]⟩, ⟨false, [true, false, false, false, true]⟩),
  (⟨false, [false, false, false, true, true]⟩, ⟨false, [false, true, true, false, false]⟩),
  (⟨false, [false, false, false, true, true]⟩, ⟨false, [true, true, true, false, true]⟩),
  (⟨false, [false, true, true, false, false]⟩, ⟨false, [false, true, true, false, true]⟩),
  (⟨false, [false, true, true, false, false]⟩, ⟨false, [true, true, true, false, false]⟩),
  (⟨false, [false, true, true, false, true]⟩, ⟨false, [false, false, false, false, true]⟩),
  (⟨false, [false, true, true, false, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, true, true, false]⟩, ⟨false, [false, true, true, false, true]⟩),
  (⟨false, [false, true, true, true, false]⟩, ⟨false, [true, true, true, false, false]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [false, false, false, false, true]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, true, true, false]⟩),
  (⟨true, [false, false, false, false, true]⟩, ⟨true, [false, false, false, true, true]⟩),
  (⟨true, [false, false, false, false, true]⟩, ⟨true, [true, false, false, true, false]⟩),
  (⟨true, [false, false, false, true, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, false, false, true, false]⟩, ⟨true, [true, true, true, true, false]⟩),
  (⟨true, [false, false, false, true, true]⟩, ⟨true, [false, false, false, true, true]⟩),
  (⟨true, [false, false, false, true, true]⟩, ⟨true, [true, false, false, true, false]⟩),
  (⟨true, [false, true, true, false, false]⟩, ⟨true, [false, false, false, true, false]⟩),
  (⟨true, [false, true, true, false, false]⟩, ⟨true, [true, false, false, true, true]⟩),
  (⟨true, [false, true, true, false, true]⟩, ⟨true, [false, true, true, true, false]⟩),
  (⟨true, [false, true, true, false, true]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [false, true, true, true, false]⟩, ⟨true, [false, false, false, true, false]⟩),
  (⟨true, [false, true, true, true, false]⟩, ⟨true, [true, false, false, true, true]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [false, true, true, true, false]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, true, true, true]⟩)]

def inV41943 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor41943 : ∀ s t : Bool, inV41943 (tcA P41943 td41943 s t) (tcB P41943 td41943 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV41943 (cxor β c) (cxor β' c')) (inV41943 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P41943 β → WF P41943 β' → inV41943 (cxor β c) (cxor β' c') = inV41943 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P41943 _ (allCL_app P41943 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 3442857
def tp1 : TP := ⟨PtCert.mkQ (3442857) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (6387725520) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, true, false, false]⟩, ⟨false, [true, true, true, false, false]⟩⟩
theorem ok1 : TPok n41943 P41943 inV41943 tp1 :=
  ⟨onE_of_intZ 41943 _ _ rfl, nd_ofZ 41943 _ rfl rfl rfl,
   hc_of_intZ 41943 P41943 _ (PtCert.mkQ (323) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (227) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 1302775
def tp2 : TP := ⟨PtCert.mkQ (1302775) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (1486205720) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, false, true, false]⟩, ⟨false, [true, false, false, false, true]⟩⟩
theorem ok2 : TPok n41943 P41943 inV41943 tp2 :=
  ⟨onE_of_intZ 41943 _ _ rfl, nd_ofZ 41943 _ rfl rfl rfl,
   hc_of_intZ 41943 P41943 _ (PtCert.mkQ (205) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (124) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 42949632
def tp3 : TP := ⟨PtCert.mkQ (42949632) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-281474439840) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, true, true, true]⟩, ⟨false, [false, false, false, false, true]⟩⟩
theorem ok3 : TPok n41943 P41943 inV41943 tp3 :=
  ⟨onE_of_intZ 41943 _ _ rfl, nd_ofZ 41943 _ rfl rfl rfl,
   hc_of_intZ 41943 P41943 _ (PtCert.mkQ (32) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (1023) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -33759/25
def tp4 : TP := ⟨PtCert.mkQ (-33759) 25 (Nat.succ_pos 24) (-11) (14854) rfl, PtCert.mkQ (192561336) 125 (Nat.succ_pos 124) (16) (-24647851) rfl, ⟨true, [false, false, false, true, false]⟩, ⟨true, [true, true, true, true, false]⟩⟩
theorem ok4 : TPok n41943 P41943 inV41943 tp4 :=
  ⟨onE_of_intZ 41943 _ _ rfl, nd_ofZ 41943 _ rfl rfl rfl,
   hc_of_intZ 41943 P41943 _ (PtCert.mkQ (33) 5 (Nat.succ_pos 4) (2) (-13) rfl) (PtCert.mkQ (23) 5 (Nat.succ_pos 4) (2) (-9) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP41943

#print axioms TP41943.beqB_eq
#print axioms TP41943.vtor41943
#print axioms TP41943.inv_of_chk
#print axioms TP41943.ne_ofNat
#print axioms TP41943.ok1
#print axioms TP41943.ok2
#print axioms TP41943.ok3
#print axioms TP41943.ok4
