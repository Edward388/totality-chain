/-
  bsd/TP142071.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_142071 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV142071    V-membership by Boolean comparison (no decidability instances)
    vtor142071                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor142071, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor142071
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP142071
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor142071 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [true, false, false, true, false]⟩),
  (⟨false, [false, false, false, false, true]⟩, ⟨false, [false, true, false, true, true]⟩),
  (⟨false, [false, false, false, false, true]⟩, ⟨false, [true, true, false, false, true]⟩),
  (⟨false, [false, false, true, false, false]⟩, ⟨false, [false, true, false, true, true]⟩),
  (⟨false, [false, false, true, false, false]⟩, ⟨false, [true, true, false, false, true]⟩),
  (⟨false, [false, false, true, false, true]⟩, ⟨false, [false, false, false, false, false]⟩),
  (⟨false, [false, false, true, false, true]⟩, ⟨false, [true, false, false, true, false]⟩),
  (⟨false, [false, true, false, true, false]⟩, ⟨false, [false, false, false, true, false]⟩),
  (⟨false, [false, true, false, true, false]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, false, true, true]⟩, ⟨false, [false, true, false, false, true]⟩),
  (⟨false, [false, true, false, true, true]⟩, ⟨false, [true, true, false, true, true]⟩),
  (⟨false, [false, true, true, true, false]⟩, ⟨false, [false, true, false, false, true]⟩),
  (⟨false, [false, true, true, true, false]⟩, ⟨false, [true, true, false, true, true]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [false, false, false, true, false]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, true, false, true]⟩),
  (⟨true, [false, false, false, false, true]⟩, ⟨true, [false, false, true, false, false]⟩),
  (⟨true, [false, false, false, false, true]⟩, ⟨true, [true, false, true, true, false]⟩),
  (⟨true, [false, false, true, false, false]⟩, ⟨true, [false, false, true, false, false]⟩),
  (⟨true, [false, false, true, false, false]⟩, ⟨true, [true, false, true, true, false]⟩),
  (⟨true, [false, false, true, false, true]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, false, true, false, true]⟩, ⟨true, [true, true, true, false, true]⟩),
  (⟨true, [false, true, false, true, false]⟩, ⟨true, [false, true, true, false, true]⟩),
  (⟨true, [false, true, false, true, false]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [false, true, false, true, true]⟩, ⟨true, [false, false, true, true, false]⟩),
  (⟨true, [false, true, false, true, true]⟩, ⟨true, [true, false, true, false, false]⟩),
  (⟨true, [false, true, true, true, false]⟩, ⟨true, [false, false, true, true, false]⟩),
  (⟨true, [false, true, true, true, false]⟩, ⟨true, [true, false, true, false, false]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [false, true, true, false, true]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, true, true, true]⟩)]

def inV142071 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor142071 : ∀ s t : Bool, inV142071 (tcA P142071 td142071 s t) (tcB P142071 td142071 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV142071 (cxor β c) (cxor β' c')) (inV142071 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P142071 β → WF P142071 β' → inV142071 (cxor β c) (cxor β' c') = inV142071 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P142071 _ (allCL_app P142071 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -19343
def tp1 : TP := ⟨PtCert.mkQ (-19343) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (19575116) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, true, false, false]⟩, ⟨true, [true, false, true, true, false]⟩⟩
theorem ok1 : TPok n142071 P142071 inV142071 tp1 :=
  ⟨onE_of_intZ 142071 _ _ rfl, nd_ofZ 142071 _ rfl rfl rfl,
   hc_of_intZ 142071 P142071 _ (PtCert.mkQ (29) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (11) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 768732
def tp2 : TP := ⟨PtCert.mkQ (768732) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (662393466) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false, true, false]⟩, ⟨false, [false, false, false, true, false]⟩⟩
theorem ok2 : TPok n142071 P142071 inV142071 tp2 :=
  ⟨onE_of_intZ 142071 _ _ rfl, nd_ofZ 142071 _ rfl rfl rfl,
   hc_of_intZ 142071 P142071 _ (PtCert.mkQ (94) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (147) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 1043487
def tp3 : TP := ⟨PtCert.mkQ (1043487) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (1056008844) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, true, false, false]⟩, ⟨false, [true, true, false, false, true]⟩⟩
theorem ok3 : TPok n142071 P142071 inV142071 tp3 :=
  ⟨onE_of_intZ 142071 _ _ rfl, nd_ofZ 142071 _ rfl rfl rfl,
   hc_of_intZ 142071 P142071 _ (PtCert.mkQ (213) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (46) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 747417/4
def tp4 : TP := ⟨PtCert.mkQ (747417) 4 (Nat.succ_pos 3) (1) (-186854) rfl, PtCert.mkQ (-419708619) 8 (Nat.succ_pos 7) (3) (-157390732) rfl, ⟨false, [false, true, false, true, true]⟩, ⟨false, [false, true, false, false, true]⟩⟩
theorem ok4 : TPok n142071 P142071 inV142071 tp4 :=
  ⟨onE_of_intZ 142071 _ _ rfl, nd_ofZ 142071 _ rfl rfl rfl,
   hc_of_intZ 142071 P142071 _ (PtCert.mkQ (11) 2 (Nat.succ_pos 1) (1) (-5) rfl) (PtCert.mkQ (29) 2 (Nat.succ_pos 1) (1) (-14) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP142071

#print axioms TP142071.beqB_eq
#print axioms TP142071.vtor142071
#print axioms TP142071.inv_of_chk
#print axioms TP142071.ne_ofNat
#print axioms TP142071.ok1
#print axioms TP142071.ok2
#print axioms TP142071.ok3
#print axioms TP142071.ok4
