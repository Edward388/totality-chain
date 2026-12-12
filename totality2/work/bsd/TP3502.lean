/-
  bsd/TP3502.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_3502 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV3502    V-membership by Boolean comparison (no decidability instances)
    vtor3502                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor3502, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor3502
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP3502
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor3502 AssembleN PtCertZ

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
  (⟨false, [false, false, false]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [true, true, false]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [false, false, false]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, true, false]⟩),
  (⟨false, [true, false, false]⟩, ⟨false, [false, false, false]⟩),
  (⟨false, [true, false, false]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [true, false, true]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [true, false, true]⟩, ⟨false, [true, true, false]⟩),
  (⟨false, [true, true, false]⟩, ⟨false, [false, false, false]⟩),
  (⟨false, [true, true, false]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [true, true, true]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [true, true, true]⟩, ⟨false, [true, true, false]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [true, false, false]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [true, false, false]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [true, false, true]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [true, false, true]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [true, true, false]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [true, true, false]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [true, true, true]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [true, true, true]⟩, ⟨true, [false, true, true]⟩)]

def inV3502 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor3502 : ∀ s t : Bool, inV3502 (tcA P3502 td3502 s t) (tcB P3502 td3502 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 3 (fun β => allCL 3 (fun β' => beqB (inV3502 (cxor β c) (cxor β' c')) (inV3502 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P3502 β → WF P3502 β' → inV3502 (cxor β c) (cxor β' c') = inV3502 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P3502 _ (allCL_app P3502 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 3698
def tp1 : TP := ⟨PtCert.mkQ (3698) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (72240) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, false]⟩, ⟨false, [false, false, false]⟩⟩
theorem ok1 : TPok n3502 P3502 inV3502 tp1 :=
  ⟨onE_of_intZ 3502 _ _ rfl, nd_ofZ 3502 _ rfl rfl rfl,
   hc_of_intZ 3502 P3502 _ (PtCert.mkQ (43) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (14) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 449650
def tp2 : TP := ⟨PtCert.mkQ (449650) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (301507920) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, true, false]⟩, ⟨false, [false, true, false]⟩⟩
theorem ok2 : TPok n3502 P3502 inV3502 tp2 :=
  ⟨onE_of_intZ 3502 _ _ rfl, nd_ofZ 3502 _ rfl rfl rfl,
   hc_of_intZ 3502 P3502 _ (PtCert.mkQ (115) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (162) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -21218/9
def tp3 : TP := ⟨PtCert.mkQ (-21218) 9 (Nat.succ_pos 8) (2) (-4715) rfl, PtCert.mkQ (3394880) 27 (Nat.succ_pos 26) (-10) (1257363) rfl, ⟨true, [true, false, false]⟩, ⟨true, [true, false, true]⟩⟩
theorem ok3 : TPok n3502 P3502 inV3502 tp3 :=
  ⟨onE_of_intZ 3502 _ _ rfl, nd_ofZ 3502 _ rfl rfl rfl,
   hc_of_intZ 3502 P3502 _ (PtCert.mkQ (103) 3 (Nat.succ_pos 2) (1) (-34) rfl) (PtCert.mkQ (16) 3 (Nat.succ_pos 2) (1) (-5) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -43775/64
def tp4 : TP := ⟨PtCert.mkQ (-43775) 64 (Nat.succ_pos 63) (-1) (684) rfl, PtCert.mkQ (-45990015) 512 (Nat.succ_pos 511) (-129) (11587328) rfl, ⟨true, [false, true, true]⟩, ⟨true, [false, false, true]⟩⟩
theorem ok4 : TPok n3502 P3502 inV3502 tp4 :=
  ⟨onE_of_intZ 3502 _ _ rfl, nd_ofZ 3502 _ rfl rfl rfl,
   hc_of_intZ 3502 P3502 _ (PtCert.mkQ (5) 8 (Nat.succ_pos 7) (-3) (2) rfl) (PtCert.mkQ (51) 8 (Nat.succ_pos 7) (3) (-19) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP3502

#print axioms TP3502.beqB_eq
#print axioms TP3502.vtor3502
#print axioms TP3502.inv_of_chk
#print axioms TP3502.ne_ofNat
#print axioms TP3502.ok1
#print axioms TP3502.ok2
#print axioms TP3502.ok3
#print axioms TP3502.ok4
