/-
  bsd/TP70941.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_70941 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV70941    V-membership by Boolean comparison (no decidability instances)
    vtor70941                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor70941, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor70941
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP70941
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor70941 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [false, false, true, false, false]⟩),
  (⟨false, [false, false, false, true, false]⟩, ⟨false, [false, true, false, false, true]⟩),
  (⟨false, [false, false, false, true, false]⟩, ⟨false, [false, true, true, false, true]⟩),
  (⟨false, [false, false, true, false, false]⟩, ⟨false, [true, false, false, true, false]⟩),
  (⟨false, [false, false, true, false, false]⟩, ⟨false, [true, false, true, true, false]⟩),
  (⟨false, [false, false, true, true, false]⟩, ⟨false, [true, true, false, true, true]⟩),
  (⟨false, [false, false, true, true, false]⟩, ⟨false, [true, true, true, true, true]⟩),
  (⟨false, [false, true, false, false, true]⟩, ⟨false, [false, true, false, true, true]⟩),
  (⟨false, [false, true, false, false, true]⟩, ⟨false, [false, true, true, true, true]⟩),
  (⟨false, [false, true, false, true, true]⟩, ⟨false, [false, false, false, true, false]⟩),
  (⟨false, [false, true, false, true, true]⟩, ⟨false, [false, false, true, true, false]⟩),
  (⟨false, [false, true, true, false, true]⟩, ⟨false, [true, true, false, false, true]⟩),
  (⟨false, [false, true, true, false, true]⟩, ⟨false, [true, true, true, false, true]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, true, false, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, false, true, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, false, false, true, false]⟩, ⟨true, [false, false, false, true, false]⟩),
  (⟨true, [false, false, false, true, false]⟩, ⟨true, [false, false, true, true, false]⟩),
  (⟨true, [false, false, true, false, false]⟩, ⟨true, [true, true, false, false, true]⟩),
  (⟨true, [false, false, true, false, false]⟩, ⟨true, [true, true, true, false, true]⟩),
  (⟨true, [false, false, true, true, false]⟩, ⟨true, [true, false, false, false, false]⟩),
  (⟨true, [false, false, true, true, false]⟩, ⟨true, [true, false, true, false, false]⟩),
  (⟨true, [false, true, false, false, true]⟩, ⟨true, [false, false, false, false, false]⟩),
  (⟨true, [false, true, false, false, true]⟩, ⟨true, [false, false, true, false, false]⟩),
  (⟨true, [false, true, false, true, true]⟩, ⟨true, [false, true, false, false, true]⟩),
  (⟨true, [false, true, false, true, true]⟩, ⟨true, [false, true, true, false, true]⟩),
  (⟨true, [false, true, true, false, true]⟩, ⟨true, [true, false, false, true, false]⟩),
  (⟨true, [false, true, true, false, true]⟩, ⟨true, [true, false, true, true, false]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, false, true, true]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, true, true, true]⟩)]

def inV70941 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor70941 : ∀ s t : Bool, inV70941 (tcA P70941 td70941 s t) (tcB P70941 td70941 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV70941 (cxor β c) (cxor β' c')) (inV70941 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P70941 β → WF P70941 β' → inV70941 (cxor β c) (cxor β' c') = inV70941 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P70941 _ (allCL_app P70941 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -26741
def tp1 : TP := ⟨PtCert.mkQ (-26741) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (10745020) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, true, true, false]⟩, ⟨true, [true, false, false, false, false]⟩⟩
theorem ok1 : TPok n70941 P70941 inV70941 tp1 :=
  ⟨onE_of_intZ 70941 _ _ rfl, nd_ofZ 70941 _ rfl rfl rfl,
   hc_of_intZ 70941 P70941 _ (PtCert.mkQ (11) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (221) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -32100
def tp2 : TP := ⟨PtCert.mkQ (-32100) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-11334510) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, false, false, true]⟩, ⟨true, [false, false, false, false, false]⟩⟩
theorem ok2 : TPok n70941 P70941 inV70941 tp2 :=
  ⟨onE_of_intZ 70941 _ _ rfl, nd_ofZ 70941 _ rfl rfl rfl,
   hc_of_intZ 70941 P70941 _ (PtCert.mkQ (10) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (321) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 10553413
def tp3 : TP := ⟨PtCert.mkQ (10553413) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (34283060812) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, true, false, false]⟩, ⟨false, [true, false, true, true, false]⟩⟩
theorem ok3 : TPok n70941 P70941 inV70941 tp3 :=
  ⟨onE_of_intZ 70941 _ _ rfl, nd_ofZ 70941 _ rfl rfl rfl,
   hc_of_intZ 70941 P70941 _ (PtCert.mkQ (901) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (154) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 22772061/121
def tp4 : TP := ⟨PtCert.mkQ (22772061) 121 (Nat.succ_pos 120) (47) (-8845346) rfl, PtCert.mkQ (100652509620) 1331 (Nat.succ_pos 1330) (-315) (23820841871) rfl, ⟨false, [false, false, true, true, false]⟩, ⟨false, [true, true, true, true, true]⟩⟩
theorem ok4 : TPok n70941 P70941 inV70941 tp4 :=
  ⟨onE_of_intZ 70941 _ _ rfl, nd_ofZ 70941 _ rfl rfl rfl,
   hc_of_intZ 70941 P70941 _ (PtCert.mkQ (321) 11 (Nat.succ_pos 10) (-5) (146) rfl) (PtCert.mkQ (10) 11 (Nat.succ_pos 10) (-1) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP70941

#print axioms TP70941.beqB_eq
#print axioms TP70941.vtor70941
#print axioms TP70941.inv_of_chk
#print axioms TP70941.ne_ofNat
#print axioms TP70941.ok1
#print axioms TP70941.ok2
#print axioms TP70941.ok3
#print axioms TP70941.ok4
