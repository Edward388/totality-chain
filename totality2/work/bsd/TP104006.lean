/-
  bsd/TP104006.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_104006 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV104006    V-membership by Boolean comparison (no decidability instances)
    vtor104006                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor104006, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor104006
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP104006
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor104006 AssembleN PtCertZ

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
  (⟨false, [false, false, false, true, false]⟩, ⟨false, [true, true, false, true, true]⟩),
  (⟨false, [false, false, true, false, false]⟩, ⟨false, [false, true, true, false, true]⟩),
  (⟨false, [false, false, true, true, false]⟩, ⟨false, [true, false, true, true, false]⟩),
  (⟨false, [false, true, false, false, true]⟩, ⟨false, [false, false, false, false, false]⟩),
  (⟨false, [false, true, false, true, true]⟩, ⟨false, [true, true, false, true, true]⟩),
  (⟨false, [false, true, true, false, true]⟩, ⟨false, [false, true, true, false, true]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, true, true, false]⟩),
  (⟨false, [true, false, false, false, false]⟩, ⟨false, [false, false, true, true, false]⟩),
  (⟨false, [true, false, false, true, false]⟩, ⟨false, [true, true, true, false, true]⟩),
  (⟨false, [true, false, true, false, false]⟩, ⟨false, [false, true, false, true, true]⟩),
  (⟨false, [true, false, true, true, false]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [true, true, false, false, true]⟩, ⟨false, [false, false, true, true, false]⟩),
  (⟨false, [true, true, false, true, true]⟩, ⟨false, [true, true, true, false, true]⟩),
  (⟨false, [true, true, true, false, true]⟩, ⟨false, [false, true, false, true, true]⟩),
  (⟨false, [true, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [false, false, false, true, false]⟩, ⟨true, [false, false, true, false, false]⟩),
  (⟨true, [false, false, true, false, false]⟩, ⟨true, [true, false, false, true, false]⟩),
  (⟨true, [false, false, true, true, false]⟩, ⟨true, [false, true, false, false, true]⟩),
  (⟨true, [false, true, false, false, true]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [false, true, false, true, true]⟩, ⟨true, [false, false, true, false, false]⟩),
  (⟨true, [false, true, true, false, true]⟩, ⟨true, [true, false, false, true, false]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [false, true, false, false, true]⟩),
  (⟨true, [true, false, false, false, false]⟩, ⟨true, [true, true, false, false, true]⟩),
  (⟨true, [true, false, false, true, false]⟩, ⟨true, [false, false, false, true, false]⟩),
  (⟨true, [true, false, true, false, false]⟩, ⟨true, [true, false, true, false, false]⟩),
  (⟨true, [true, false, true, true, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [true, true, false, false, true]⟩, ⟨true, [true, true, false, false, true]⟩),
  (⟨true, [true, true, false, true, true]⟩, ⟨true, [false, false, false, true, false]⟩),
  (⟨true, [true, true, true, false, true]⟩, ⟨true, [true, false, true, false, false]⟩),
  (⟨true, [true, true, true, true, true]⟩, ⟨true, [false, true, true, true, true]⟩)]

def inV104006 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor104006 : ∀ s t : Bool, inV104006 (tcA P104006 td104006 s t) (tcB P104006 td104006 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV104006 (cxor β c) (cxor β' c')) (inV104006 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P104006 β → WF P104006 β' → inV104006 (cxor β c) (cxor β' c') = inV104006 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P104006 _ (allCL_app P104006 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -38
def tp1 : TP := ⟨PtCert.mkQ (-38) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (641136) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, false, false, true, false]⟩, ⟨true, [false, false, false, true, false]⟩⟩
theorem ok1 : TPok n104006 P104006 inV104006 tp1 :=
  ⟨onE_of_intZ 104006 _ _ rfl, nd_ofZ 104006 _ rfl rfl rfl,
   hc_of_intZ 104006 P104006 _ (PtCert.mkQ (1) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (74) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -322
def tp2 : TP := ⟨PtCert.mkQ (-322) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (1866312) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, true, false, false, true]⟩, ⟨true, [true, true, false, false, true]⟩⟩
theorem ok2 : TPok n104006 P104006 inV104006 tp2 :=
  ⟨onE_of_intZ 104006 _ _ rfl, nd_ofZ 104006 _ rfl rfl rfl,
   hc_of_intZ 104006 P104006 _ (PtCert.mkQ (1) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (18) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 208658
def tp3 : TP := ⟨PtCert.mkQ (208658) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (82628568) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, false, false, false]⟩, ⟨false, [false, false, true, true, false]⟩⟩
theorem ok3 : TPok n104006 P104006 inV104006 tp3 :=
  ⟨onE_of_intZ 104006 _ _ rfl, nd_ofZ 104006 _ rfl rfl rfl,
   hc_of_intZ 104006 P104006 _ (PtCert.mkQ (323) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (18) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -51842
def tp4 : TP := ⟨PtCert.mkQ (-51842) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (20529432) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, false, false, false, false]⟩, ⟨true, [true, true, false, false, true]⟩⟩
theorem ok4 : TPok n104006 P104006 inV104006 tp4 :=
  ⟨onE_of_intZ 104006 _ _ rfl, nd_ofZ 104006 _ rfl rfl rfl,
   hc_of_intZ 104006 P104006 _ (PtCert.mkQ (161) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (22) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 5: x = 104652
def tp5 : TP := ⟨PtCert.mkQ (104652) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-3755844) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, true, true, false]⟩, ⟨false, [true, false, true, true, false]⟩⟩
theorem ok5 : TPok n104006 P104006 inV104006 tp5 :=
  ⟨onE_of_intZ 104006 _ _ rfl, nd_ofZ 104006 _ rfl rfl rfl,
   hc_of_intZ 104006 P104006 _ (PtCert.mkQ (18) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (1) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP104006

#print axioms TP104006.beqB_eq
#print axioms TP104006.vtor104006
#print axioms TP104006.inv_of_chk
#print axioms TP104006.ne_ofNat
#print axioms TP104006.ok1
#print axioms TP104006.ok2
#print axioms TP104006.ok3
#print axioms TP104006.ok4
#print axioms TP104006.ok5
