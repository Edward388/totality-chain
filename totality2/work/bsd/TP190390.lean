/-
  bsd/TP190390.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_190390 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV190390    V-membership by Boolean comparison (no decidability instances)
    vtor190390                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor190390, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor190390
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP190390
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor190390 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [true, true, false, true]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [true, true, false, true]⟩),
  (⟨false, [true, true, false, false]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [true, true, false, false]⟩, ⟨false, [false, true, false, true]⟩),
  (⟨false, [true, true, false, true]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [true, true, false, true]⟩, ⟨false, [false, true, false, true]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, false, true, false]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [false, false, true, false]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [true, true, false, false]⟩, ⟨true, [true, false, true, false]⟩),
  (⟨true, [true, true, false, false]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [true, true, false, true]⟩, ⟨true, [true, false, true, false]⟩),
  (⟨true, [true, true, false, true]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, true]⟩)]

def inV190390 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor190390 : ∀ s t : Bool, inV190390 (tcA P190390 td190390 s t) (tcB P190390 td190390 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV190390 (cxor β c) (cxor β' c')) (inV190390 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P190390 β → WF P190390 β' → inV190390 (cxor β c) (cxor β' c') = inV190390 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P190390 _ (allCL_app P190390 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -62410
def tp1 : TP := ⟨PtCert.mkQ (-62410) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (44935200) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, true, false, false]⟩, ⟨true, [true, false, true, false]⟩⟩
theorem ok1 : TPok n190390 P190390 inV190390 tp1 :=
  ⟨onE_of_intZ 190390 _ _ rfl, nd_ofZ 190390 _ rfl rfl rfl,
   hc_of_intZ 190390 P190390 _ (PtCert.mkQ (79) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (40) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 580810
def tp2 : TP := ⟨PtCert.mkQ (580810) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (418183200) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, true, false, false]⟩, ⟨false, [false, true, false, true]⟩⟩
theorem ok2 : TPok n190390 P190390 inV190390 tp2 :=
  ⟨onE_of_intZ 190390 _ _ rfl, nd_ofZ 190390 _ rfl rfl rfl,
   hc_of_intZ 190390 P190390 _ (PtCert.mkQ (241) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (18) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 9931369/36
def tp3 : TP := ⟨PtCert.mkQ (9931369) 36 (Nat.succ_pos 35) (-11) (3034585) rfl, PtCert.mkQ (22649441003) 216 (Nat.succ_pos 215) (-37) (3879765357) rfl, ⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, true]⟩⟩
theorem ok3 : TPok n190390 P190390 inV190390 tp3 :=
  ⟨onE_of_intZ 190390 _ _ rfl, nd_ofZ 190390 _ rfl rfl rfl,
   hc_of_intZ 190390 P190390 _ (PtCert.mkQ (203) 6 (Nat.succ_pos 5) (-1) (34) rfl) (PtCert.mkQ (113) 6 (Nat.succ_pos 5) (-1) (19) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -1542159/16
def tp4 : TP := ⟨PtCert.mkQ (-1542159) 16 (Nat.succ_pos 15) (-1) (96385) rfl, PtCert.mkQ (-3262351689) 64 (Nat.succ_pos 63) (-7) (356819716) rfl, ⟨true, [false, false, true, true]⟩, ⟨true, [false, false, true, false]⟩⟩
theorem ok4 : TPok n190390 P190390 inV190390 tp4 :=
  ⟨onE_of_intZ 190390 _ _ rfl, nd_ofZ 190390 _ rfl rfl rfl,
   hc_of_intZ 190390 P190390 _ (PtCert.mkQ (9) 4 (Nat.succ_pos 3) (1) (-2) rfl) (PtCert.mkQ (241) 4 (Nat.succ_pos 3) (1) (-60) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP190390

#print axioms TP190390.beqB_eq
#print axioms TP190390.vtor190390
#print axioms TP190390.inv_of_chk
#print axioms TP190390.ne_ofNat
#print axioms TP190390.ok1
#print axioms TP190390.ok2
#print axioms TP190390.ok3
#print axioms TP190390.ok4
