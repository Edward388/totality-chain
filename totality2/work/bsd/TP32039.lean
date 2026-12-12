/-
  bsd/TP32039.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_32039 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV32039    V-membership by Boolean comparison (no decidability instances)
    vtor32039                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor32039, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor32039
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP32039
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor32039 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, true]⟩)]

def inV32039 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor32039 : ∀ s t : Bool, inV32039 (tcA P32039 td32039 s t) (tcB P32039 td32039 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV32039 (cxor β c) (cxor β' c')) (inV32039 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P32039 β → WF P32039 β' → inV32039 (cxor β c) (cxor β' c') = inV32039 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P32039 _ (allCL_app P32039 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 59248
def tp1 : TP := ⟨PtCert.mkQ (59248) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (12131028) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false, false]⟩, ⟨false, [false, true, true, false]⟩⟩
theorem ok1 : TPok n32039 P32039 inV32039 tp1 :=
  ⟨onE_of_intZ 32039 _ _ rfl, nd_ofZ 32039 _ rfl rfl rfl,
   hc_of_intZ 32039 P32039 _ (PtCert.mkQ (92) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (13) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 641447
def tp2 : TP := ⟨PtCert.mkQ (641447) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (513096144) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, true, false]⟩, ⟨false, [true, false, false, false]⟩⟩
theorem ok2 : TPok n32039 P32039 inV32039 tp2 :=
  ⟨onE_of_intZ 32039 _ _ rfl, nd_ofZ 32039 _ rfl rfl rfl,
   hc_of_intZ 32039 P32039 _ (PtCert.mkQ (167) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (552) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -277207/16
def tp3 : TP := ⟨PtCert.mkQ (-277207) 16 (Nat.succ_pos 15) (7) (-121278) rfl, PtCert.mkQ (227032533) 64 (Nat.succ_pos 63) (-3) (10642150) rfl, ⟨true, [false, true, false, false]⟩, ⟨true, [false, false, false, true]⟩⟩
theorem ok3 : TPok n32039 P32039 inV32039 tp3 :=
  ⟨onE_of_intZ 32039 _ _ rfl, nd_ofZ 32039 _ rfl rfl rfl,
   hc_of_intZ 32039 P32039 _ (PtCert.mkQ (199) 4 (Nat.succ_pos 3) (-1) (50) rfl) (PtCert.mkQ (63) 4 (Nat.succ_pos 3) (-1) (16) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -773513/81
def tp4 : TP := ⟨PtCert.mkQ (-773513) 81 (Nat.succ_pos 80) (35) (-334234) rfl, PtCert.mkQ (-2178688616) 729 (Nat.succ_pos 728) (53) (-158395743) rfl, ⟨true, [false, false, true, true]⟩, ⟨true, [true, false, false, true]⟩⟩
theorem ok4 : TPok n32039 P32039 inV32039 tp4 :=
  ⟨onE_of_intZ 32039 _ _ rfl, nd_ofZ 32039 _ rfl rfl rfl,
   hc_of_intZ 32039 P32039 _ (PtCert.mkQ (13) 9 (Nat.succ_pos 8) (-2) (3) rfl) (PtCert.mkQ (92) 9 (Nat.succ_pos 8) (-4) (41) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP32039

#print axioms TP32039.beqB_eq
#print axioms TP32039.vtor32039
#print axioms TP32039.inv_of_chk
#print axioms TP32039.ne_ofNat
#print axioms TP32039.ok1
#print axioms TP32039.ok2
#print axioms TP32039.ok3
#print axioms TP32039.ok4
