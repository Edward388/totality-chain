/-
  bsd/TP108717.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_108717 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV108717    V-membership by Boolean comparison (no decidability instances)
    vtor108717                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor108717, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor108717
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP108717
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor108717 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, true]⟩, ⟨false, [false, true, true, true, false]⟩),
  (⟨false, [false, false, false, true, false]⟩, ⟨false, [false, false, true, false, false]⟩),
  (⟨false, [false, false, false, true, true]⟩, ⟨false, [false, true, false, true, false]⟩),
  (⟨false, [false, false, true, false, false]⟩, ⟨false, [false, false, true, false, false]⟩),
  (⟨false, [false, false, true, false, true]⟩, ⟨false, [false, true, false, true, false]⟩),
  (⟨false, [false, false, true, true, false]⟩, ⟨false, [false, false, false, false, false]⟩),
  (⟨false, [false, false, true, true, true]⟩, ⟨false, [false, true, true, true, false]⟩),
  (⟨false, [false, true, false, false, false]⟩, ⟨false, [true, true, true, true, false]⟩),
  (⟨false, [false, true, false, false, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, false, true, false]⟩, ⟨false, [true, true, false, true, false]⟩),
  (⟨false, [false, true, false, true, true]⟩, ⟨false, [true, false, true, false, false]⟩),
  (⟨false, [false, true, true, false, false]⟩, ⟨false, [true, true, false, true, false]⟩),
  (⟨false, [false, true, true, false, true]⟩, ⟨false, [true, false, true, false, false]⟩),
  (⟨false, [false, true, true, true, false]⟩, ⟨false, [true, true, true, true, false]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, false, false, false, true]⟩, ⟨true, [false, false, false, false, true]⟩),
  (⟨true, [false, false, false, true, false]⟩, ⟨true, [false, true, false, true, true]⟩),
  (⟨true, [false, false, false, true, true]⟩, ⟨true, [false, false, true, false, true]⟩),
  (⟨true, [false, false, true, false, false]⟩, ⟨true, [false, true, false, true, true]⟩),
  (⟨true, [false, false, true, false, true]⟩, ⟨true, [false, false, true, false, true]⟩),
  (⟨true, [false, false, true, true, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, false, true, true, true]⟩, ⟨true, [false, false, false, false, true]⟩),
  (⟨true, [false, true, false, false, false]⟩, ⟨true, [true, false, false, false, true]⟩),
  (⟨true, [false, true, false, false, true]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [false, true, false, true, false]⟩, ⟨true, [true, false, true, false, true]⟩),
  (⟨true, [false, true, false, true, true]⟩, ⟨true, [true, true, false, true, true]⟩),
  (⟨true, [false, true, true, false, false]⟩, ⟨true, [true, false, true, false, true]⟩),
  (⟨true, [false, true, true, false, true]⟩, ⟨true, [true, true, false, true, true]⟩),
  (⟨true, [false, true, true, true, false]⟩, ⟨true, [true, false, false, false, true]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, true, true, true]⟩)]

def inV108717 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor108717 : ∀ s t : Bool, inV108717 (tcA P108717 td108717 s t) (tcB P108717 td108717 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV108717 (cxor β c) (cxor β' c')) (inV108717 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P108717 β → WF P108717 β' → inV108717 (cxor β c) (cxor β' c') = inV108717 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P108717 _ (allCL_app P108717 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 141267
def tp1 : TP := ⟨PtCert.mkQ (141267) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (33904080) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false, false, false]⟩, ⟨false, [true, true, true, true, false]⟩⟩
theorem ok1 : TPok n108717 P108717 inV108717 tp1 :=
  ⟨onE_of_intZ 108717 _ _ rfl, nd_ofZ 108717 _ rfl rfl rfl,
   hc_of_intZ 108717 P108717 _ (PtCert.mkQ (217) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (5) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -83667
def tp2 : TP := ⟨PtCert.mkQ (-83667) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (20080080) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, false, false, false]⟩, ⟨true, [true, false, false, false, true]⟩⟩
theorem ok2 : TPok n108717 P108717 inV108717 tp2 :=
  ⟨onE_of_intZ 108717 _ _ rfl, nd_ofZ 108717 _ rfl rfl rfl,
   hc_of_intZ 108717 P108717 _ (PtCert.mkQ (167) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (24) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 323733
def tp3 : TP := ⟨PtCert.mkQ (323733) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (173498940) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false, true, false]⟩, ⟨false, [true, true, false, true, false]⟩⟩
theorem ok3 : TPok n108717 P108717 inV108717 tp3 :=
  ⟨onE_of_intZ 108717 _ _ rfl, nd_ofZ 108717 _ rfl rfl rfl,
   hc_of_intZ 108717 P108717 _ (PtCert.mkQ (59) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (34) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -905975/64
def tp4 : TP := ⟨PtCert.mkQ (-905975) 64 (Nat.succ_pos 63) (7) (-99091) rfl, PtCert.mkQ (-6566325605) 512 (Nat.succ_pos 511) (109) (-1397909162) rfl, ⟨true, [false, false, true, true, true]⟩, ⟨true, [false, false, false, false, true]⟩⟩
theorem ok4 : TPok n108717 P108717 inV108717 tp4 :=
  ⟨onE_of_intZ 108717 _ _ rfl, nd_ofZ 108717 _ rfl rfl rfl,
   hc_of_intZ 108717 P108717 _ (PtCert.mkQ (5) 8 (Nat.succ_pos 7) (-3) (2) rfl) (PtCert.mkQ (217) 8 (Nat.succ_pos 7) (1) (-27) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 5: x = 41440273/256
def tp5 : TP := ⟨PtCert.mkQ (41440273) 256 (Nat.succ_pos 255) (-15) (2428141) rfl, PtCert.mkQ (197650662265) 4096 (Nat.succ_pos 4095) (1737) (-83818164149) rfl, ⟨false, [false, false, true, true, false]⟩, ⟨false, [false, false, false, false, false]⟩⟩
theorem ok5 : TPok n108717 P108717 inV108717 tp5 :=
  ⟨onE_of_intZ 108717 _ _ rfl, nd_ofZ 108717 _ rfl rfl rfl,
   hc_of_intZ 108717 P108717 _ (PtCert.mkQ (437) 16 (Nat.succ_pos 15) (-3) (82) rfl) (PtCert.mkQ (3689) 16 (Nat.succ_pos 15) (-7) (1614) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP108717

#print axioms TP108717.beqB_eq
#print axioms TP108717.vtor108717
#print axioms TP108717.inv_of_chk
#print axioms TP108717.ne_ofNat
#print axioms TP108717.ok1
#print axioms TP108717.ok2
#print axioms TP108717.ok3
#print axioms TP108717.ok4
#print axioms TP108717.ok5
