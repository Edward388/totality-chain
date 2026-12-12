/-
  bsd/TP32893.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_32893 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV32893    V-membership by Boolean comparison (no decidability instances)
    vtor32893                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor32893, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor32893
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP32893
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor32893 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, true]⟩)]

def inV32893 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor32893 : ∀ s t : Bool, inV32893 (tcA P32893 td32893 s t) (tcB P32893 td32893 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV32893 (cxor β c) (cxor β' c')) (inV32893 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P32893 β → WF P32893 β' → inV32893 (cxor β c) (cxor β' c') = inV32893 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P32893 _ (allCL_app P32893 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 35557
def tp1 : TP := ⟨PtCert.mkQ (35557) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (2546340) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, true, false]⟩, ⟨false, [true, false, true, false]⟩⟩
theorem ok1 : TPok n32893 P32893 inV32893 tp1 :=
  ⟨onE_of_intZ 32893 _ _ rfl, nd_ofZ 32893 _ rfl rfl rfl,
   hc_of_intZ 32893 P32893 _ (PtCert.mkQ (31) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (6) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -86247/4
def tp2 : TP := ⟨PtCert.mkQ (-86247) 4 (Nat.succ_pos 3) (-1) (21562) rfl, PtCert.mkQ (29180235) 8 (Nat.succ_pos 7) (3) (-10942588) rfl, ⟨true, [false, true, false, false]⟩, ⟨true, [false, true, true, false]⟩⟩
theorem ok2 : TPok n32893 P32893 inV32893 tp2 :=
  ⟨onE_of_intZ 32893 _ _ rfl, nd_ofZ 32893 _ rfl rfl rfl,
   hc_of_intZ 32893 P32893 _ (PtCert.mkQ (111) 2 (Nat.succ_pos 1) (1) (-55) rfl) (PtCert.mkQ (29) 2 (Nat.succ_pos 1) (1) (-14) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 451612/9
def tp3 : TP := ⟨PtCert.mkQ (451612) 9 (Nat.succ_pos 8) (1) (-50179) rfl, PtCert.mkQ (229193090) 27 (Nat.succ_pos 26) (-1) (8488633) rfl, ⟨false, [false, true, false, false]⟩, ⟨false, [false, false, false, true]⟩⟩
theorem ok3 : TPok n32893 P32893 inV32893 tp3 :=
  ⟨onE_of_intZ 32893 _ _ rfl, nd_ofZ 32893 _ rfl rfl rfl,
   hc_of_intZ 32893 P32893 _ (PtCert.mkQ (254) 3 (Nat.succ_pos 2) (-1) (85) rfl) (PtCert.mkQ (35) 3 (Nat.succ_pos 2) (-1) (12) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -32004/25
def tp4 : TP := ⟨PtCert.mkQ (-32004) 25 (Nat.succ_pos 24) (-6) (7681) rfl, PtCert.mkQ (-146999706) 125 (Nat.succ_pos 124) (-54) (63503873) rfl, ⟨true, [false, true, false, true]⟩, ⟨true, [false, true, false, true]⟩⟩
theorem ok4 : TPok n32893 P32893 inV32893 tp4 :=
  ⟨onE_of_intZ 32893 _ _ rfl, nd_ofZ 32893 _ rfl rfl rfl,
   hc_of_intZ 32893 P32893 _ (PtCert.mkQ (6) 5 (Nat.succ_pos 4) (1) (-1) rfl) (PtCert.mkQ (31) 5 (Nat.succ_pos 4) (1) (-6) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP32893

#print axioms TP32893.beqB_eq
#print axioms TP32893.vtor32893
#print axioms TP32893.inv_of_chk
#print axioms TP32893.ne_ofNat
#print axioms TP32893.ok1
#print axioms TP32893.ok2
#print axioms TP32893.ok3
#print axioms TP32893.ok4
