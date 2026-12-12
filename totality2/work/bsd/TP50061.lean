/-
  bsd/TP50061.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_50061 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV50061    V-membership by Boolean comparison (no decidability instances)
    vtor50061                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor50061, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor50061
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP50061
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor50061 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [false, false, false, true, false]⟩),
  (⟨false, [false, false, false, false, true]⟩, ⟨false, [false, true, true, false, false]⟩),
  (⟨false, [false, false, false, false, true]⟩, ⟨false, [false, true, true, true, false]⟩),
  (⟨false, [false, false, false, true, false]⟩, ⟨false, [true, false, false, false, true]⟩),
  (⟨false, [false, false, false, true, false]⟩, ⟨false, [true, false, false, true, true]⟩),
  (⟨false, [false, false, false, true, true]⟩, ⟨false, [true, true, true, false, true]⟩),
  (⟨false, [false, false, false, true, true]⟩, ⟨false, [true, true, true, true, true]⟩),
  (⟨false, [false, true, true, false, false]⟩, ⟨false, [false, true, true, false, true]⟩),
  (⟨false, [false, true, true, false, false]⟩, ⟨false, [false, true, true, true, true]⟩),
  (⟨false, [false, true, true, false, true]⟩, ⟨false, [false, false, false, false, true]⟩),
  (⟨false, [false, true, true, false, true]⟩, ⟨false, [false, false, false, true, true]⟩),
  (⟨false, [false, true, true, true, false]⟩, ⟨false, [true, true, true, false, false]⟩),
  (⟨false, [false, true, true, true, false]⟩, ⟨false, [true, true, true, true, false]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, false, true, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, true, false, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, false, false, false, true]⟩, ⟨true, [false, false, false, false, true]⟩),
  (⟨true, [false, false, false, false, true]⟩, ⟨true, [false, false, false, true, true]⟩),
  (⟨true, [false, false, false, true, false]⟩, ⟨true, [true, true, true, false, false]⟩),
  (⟨true, [false, false, false, true, false]⟩, ⟨true, [true, true, true, true, false]⟩),
  (⟨true, [false, false, false, true, true]⟩, ⟨true, [true, false, false, false, false]⟩),
  (⟨true, [false, false, false, true, true]⟩, ⟨true, [true, false, false, true, false]⟩),
  (⟨true, [false, true, true, false, false]⟩, ⟨true, [false, false, false, false, false]⟩),
  (⟨true, [false, true, true, false, false]⟩, ⟨true, [false, false, false, true, false]⟩),
  (⟨true, [false, true, true, false, true]⟩, ⟨true, [false, true, true, false, false]⟩),
  (⟨true, [false, true, true, false, true]⟩, ⟨true, [false, true, true, true, false]⟩),
  (⟨true, [false, true, true, true, false]⟩, ⟨true, [true, false, false, false, true]⟩),
  (⟨true, [false, true, true, true, false]⟩, ⟨true, [true, false, false, true, true]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, true, false, true]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, true, true, true]⟩)]

def inV50061 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor50061 : ∀ s t : Bool, inV50061 (tcA P50061 td50061 s t) (tcB P50061 td50061 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV50061 (cxor β c) (cxor β' c')) (inV50061 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P50061 β → WF P50061 β' → inV50061 (cxor β c) (cxor β' c') = inV50061 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P50061 _ (allCL_app P50061 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 62197
def tp1 : TP := ⟨PtCert.mkQ (62197) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (9205156) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, false, true, false]⟩, ⟨false, [true, false, false, true, true]⟩⟩
theorem ok1 : TPok n50061 P50061 inV50061 tp1 :=
  ⟨onE_of_intZ 50061 _ _ rfl, nd_ofZ 50061 _ rfl rfl rfl,
   hc_of_intZ 50061 P50061 _ (PtCert.mkQ (41) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (2) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -38148
def tp2 : TP := ⟨PtCert.mkQ (-38148) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (6331446) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, true, false, false]⟩, ⟨true, [false, false, false, false, false]⟩⟩
theorem ok2 : TPok n50061 P50061 inV50061 tp2 :=
  ⟨onE_of_intZ 50061 _ _ rfl, nd_ofZ 50061 _ rfl rfl rfl,
   hc_of_intZ 50061 P50061 _ (PtCert.mkQ (34) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (297) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -40293
def tp3 : TP := ⟨PtCert.mkQ (-40293) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (5963364) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false, true, false]⟩, ⟨true, [true, true, true, false, false]⟩⟩
theorem ok3 : TPok n50061 P50061 inV50061 tp3 :=
  ⟨onE_of_intZ 50061 _ _ rfl, nd_ofZ 50061 _ rfl rfl rfl,
   hc_of_intZ 50061 P50061 _ (PtCert.mkQ (33) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (37) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -5412
def tp4 : TP := ⟨PtCert.mkQ (-5412) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-3661218) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, true, false, true]⟩, ⟨true, [false, true, true, false, false]⟩⟩
theorem ok4 : TPok n50061 P50061 inV50061 tp4 :=
  ⟨onE_of_intZ 50061 _ _ rfl, nd_ofZ 50061 _ rfl rfl rfl,
   hc_of_intZ 50061 P50061 _ (PtCert.mkQ (2) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (41) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP50061

#print axioms TP50061.beqB_eq
#print axioms TP50061.vtor50061
#print axioms TP50061.inv_of_chk
#print axioms TP50061.ne_ofNat
#print axioms TP50061.ok1
#print axioms TP50061.ok2
#print axioms TP50061.ok3
#print axioms TP50061.ok4
