/-
  bsd/TP128030.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_128030 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV128030    V-membership by Boolean comparison (no decidability instances)
    vtor128030                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor128030, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor128030
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP128030
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor128030 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, true]⟩, ⟨false, [true, false, true, false, false]⟩),
  (⟨false, [false, false, false, true, false]⟩, ⟨false, [true, true, true, false, true]⟩),
  (⟨false, [false, false, false, true, true]⟩, ⟨false, [false, true, false, false, true]⟩),
  (⟨false, [false, true, false, false, false]⟩, ⟨false, [false, false, true, false, false]⟩),
  (⟨false, [false, true, false, false, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, false, true, false]⟩, ⟨false, [true, true, false, false, true]⟩),
  (⟨false, [false, true, false, true, true]⟩, ⟨false, [false, true, true, false, true]⟩),
  (⟨false, [true, false, true, false, false]⟩, ⟨false, [true, true, true, false, true]⟩),
  (⟨false, [true, false, true, false, true]⟩, ⟨false, [false, true, false, false, true]⟩),
  (⟨false, [true, false, true, true, false]⟩, ⟨false, [false, false, false, false, false]⟩),
  (⟨false, [true, false, true, true, true]⟩, ⟨false, [true, false, true, false, false]⟩),
  (⟨false, [true, true, true, false, false]⟩, ⟨false, [true, true, false, false, true]⟩),
  (⟨false, [true, true, true, false, true]⟩, ⟨false, [false, true, true, false, true]⟩),
  (⟨false, [true, true, true, true, false]⟩, ⟨false, [false, false, true, false, false]⟩),
  (⟨false, [true, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [false, false, false, false, true]⟩, ⟨true, [false, true, false, true, true]⟩),
  (⟨true, [false, false, false, true, false]⟩, ⟨true, [false, false, false, true, false]⟩),
  (⟨true, [false, false, false, true, true]⟩, ⟨true, [true, false, true, true, false]⟩),
  (⟨true, [false, true, false, false, false]⟩, ⟨true, [true, true, false, true, true]⟩),
  (⟨true, [false, true, false, false, true]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, true, false, true, false]⟩, ⟨true, [false, false, true, true, false]⟩),
  (⟨true, [false, true, false, true, true]⟩, ⟨true, [true, false, false, true, false]⟩),
  (⟨true, [true, false, true, false, false]⟩, ⟨true, [false, false, false, true, false]⟩),
  (⟨true, [true, false, true, false, true]⟩, ⟨true, [true, false, true, true, false]⟩),
  (⟨true, [true, false, true, true, false]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [true, false, true, true, true]⟩, ⟨true, [false, true, false, true, true]⟩),
  (⟨true, [true, true, true, false, false]⟩, ⟨true, [false, false, true, true, false]⟩),
  (⟨true, [true, true, true, false, true]⟩, ⟨true, [true, false, false, true, false]⟩),
  (⟨true, [true, true, true, true, false]⟩, ⟨true, [true, true, false, true, true]⟩),
  (⟨true, [true, true, true, true, true]⟩, ⟨true, [false, true, true, true, true]⟩)]

def inV128030 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor128030 : ∀ s t : Bool, inV128030 (tcA P128030 td128030 s t) (tcB P128030 td128030 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV128030 (cxor β c) (cxor β' c')) (inV128030 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P128030 β → WF P128030 β' → inV128030 (cxor β c) (cxor β' c') = inV128030 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P128030 _ (allCL_app P128030 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -67270
def tp1 : TP := ⟨PtCert.mkQ (-67270) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (28253400) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, true, true, false, false]⟩, ⟨true, [false, false, true, true, false]⟩⟩
theorem ok1 : TPok n128030 P128030 inV128030 tp1 :=
  ⟨onE_of_intZ 128030 _ _ rfl, nd_ofZ 128030 _ rfl rfl rfl,
   hc_of_intZ 128030 P128030 _ (PtCert.mkQ (31) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (30) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 302080
def tp2 : TP := ⟨PtCert.mkQ (302080) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (150379200) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false, false, true]⟩, ⟨false, [true, false, false, false, false]⟩⟩
theorem ok2 : TPok n128030 P128030 inV128030 tp2 :=
  ⟨onE_of_intZ 128030 _ _ rfl, nd_ofZ 128030 _ rfl rfl rfl,
   hc_of_intZ 128030 P128030 _ (PtCert.mkQ (32) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (295) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 243670
def tp3 : TP := ⟨PtCert.mkQ (243670) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (102341400) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, true, true, false, false]⟩, ⟨false, [true, true, false, false, true]⟩⟩
theorem ok3 : TPok n128030 P128030 inV128030 tp3 :=
  ⟨onE_of_intZ 128030 _ _ rfl, nd_ofZ 128030 _ rfl rfl rfl,
   hc_of_intZ 128030 P128030 _ (PtCert.mkQ (59) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (14) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 566636
def tp4 : TP := ⟨PtCert.mkQ (566636) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (415506084) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, false, false, true]⟩, ⟨false, [true, false, true, false, false]⟩⟩
theorem ok4 : TPok n128030 P128030 inV128030 tp4 :=
  ⟨onE_of_intZ 128030 _ _ rfl, nd_ofZ 128030 _ rfl rfl rfl,
   hc_of_intZ 128030 P128030 _ (PtCert.mkQ (98) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (177) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 5: x = 316386
def tp5 : TP := ⟨PtCert.mkQ (316386) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-162739584) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, true, true, false]⟩, ⟨false, [false, false, false, false, false]⟩⟩
theorem ok5 : TPok n128030 P128030 inV128030 tp5 :=
  ⟨onE_of_intZ 128030 _ _ rfl, nd_ofZ 128030 _ rfl rfl rfl,
   hc_of_intZ 128030 P128030 _ (PtCert.mkQ (27) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (434) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP128030

#print axioms TP128030.beqB_eq
#print axioms TP128030.vtor128030
#print axioms TP128030.inv_of_chk
#print axioms TP128030.ne_ofNat
#print axioms TP128030.ok1
#print axioms TP128030.ok2
#print axioms TP128030.ok3
#print axioms TP128030.ok4
#print axioms TP128030.ok5
