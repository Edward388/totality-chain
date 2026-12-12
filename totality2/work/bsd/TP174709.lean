/-
  bsd/TP174709.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_174709 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV174709    V-membership by Boolean comparison (no decidability instances)
    vtor174709                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor174709, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor174709
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP174709
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor174709 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, true, false, true]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [true, true, false, true]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [false, true, false, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, true, false, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, false, true, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [true, false, true, false]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [false, false, true, false]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, false, true, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, true]⟩)]

def inV174709 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor174709 : ∀ s t : Bool, inV174709 (tcA P174709 td174709 s t) (tcB P174709 td174709 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV174709 (cxor β c) (cxor β' c')) (inV174709 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P174709 β → WF P174709 β' → inV174709 (cxor β c) (cxor β' c') = inV174709 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P174709 _ (allCL_app P174709 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 796348
def tp1 : TP := ⟨PtCert.mkQ (796348) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (693334698) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false, true]⟩, ⟨false, [false, false, false, true]⟩⟩
theorem ok1 : TPok n174709 P174709 inV174709 tp1 :=
  ⟨onE_of_intZ 174709 _ _ rfl, nd_ofZ 174709 _ rfl rfl rfl,
   hc_of_intZ 174709 P174709 _ (PtCert.mkQ (14) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (51) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -111843
def tp2 : TP := ⟨PtCert.mkQ (-111843) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-44886324) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, true, false]⟩, ⟨true, [true, true, true, false]⟩⟩
theorem ok2 : TPok n174709 P174709 inV174709 tp2 :=
  ⟨onE_of_intZ 174709 _ _ rfl, nd_ofZ 174709 _ rfl rfl rfl,
   hc_of_intZ 174709 P174709 _ (PtCert.mkQ (51) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (14) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 2456203/9
def tp3 : TP := ⟨PtCert.mkQ (2456203) 9 (Nat.succ_pos 8) (-2) (545823) rfl, PtCert.mkQ (-2957268412) 27 (Nat.succ_pos 26) (10) (-1095284597) rfl, ⟨false, [false, false, true, false]⟩, ⟨false, [true, false, false, true]⟩⟩
theorem ok3 : TPok n174709 P174709 inV174709 tp3 :=
  ⟨onE_of_intZ 174709 _ _ rfl, nd_ofZ 174709 _ rfl rfl rfl,
   hc_of_intZ 174709 P174709 _ (PtCert.mkQ (239) 3 (Nat.succ_pos 2) (-1) (80) rfl) (PtCert.mkQ (43) 3 (Nat.succ_pos 2) (1) (-14) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -331091099/2025
def tp4 : TP := ⟨PtCert.mkQ (-331091099) 2025 (Nat.succ_pos 2024) (449) (-73412298) rfl, PtCert.mkQ (2268514203524) 91125 (Nat.succ_pos 91124) (24974) (-621716035323) rfl, ⟨true, [false, true, true, false]⟩, ⟨true, [true, false, true, false]⟩⟩
theorem ok4 : TPok n174709 P174709 inV174709 tp4 :=
  ⟨onE_of_intZ 174709 _ _ rfl, nd_ofZ 174709 _ rfl rfl rfl,
   hc_of_intZ 174709 P174709 _ (PtCert.mkQ (673) 45 (Nat.succ_pos 44) (22) (-329) rfl) (PtCert.mkQ (2822) 45 (Nat.succ_pos 44) (-7) (439) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP174709

#print axioms TP174709.beqB_eq
#print axioms TP174709.vtor174709
#print axioms TP174709.inv_of_chk
#print axioms TP174709.ne_ofNat
#print axioms TP174709.ok1
#print axioms TP174709.ok2
#print axioms TP174709.ok3
#print axioms TP174709.ok4
