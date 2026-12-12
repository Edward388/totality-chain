/-
  bsd/TP29294.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_29294 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV29294    V-membership by Boolean comparison (no decidability instances)
    vtor29294                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor29294, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor29294
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP29294
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor29294 AssembleN PtCertZ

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

def inV29294 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor29294 : ∀ s t : Bool, inV29294 (tcA P29294 td29294 s t) (tcB P29294 td29294 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 3 (fun β => allCL 3 (fun β' => beqB (inV29294 (cxor β c) (cxor β' c')) (inV29294 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P29294 β → WF P29294 β' → inV29294 (cxor β c) (cxor β' c') = inV29294 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P29294 _ (allCL_app P29294 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 169362
def tp1 : TP := ⟨PtCert.mkQ (169362) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (68648064) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, false]⟩, ⟨false, [false, true, false]⟩⟩
theorem ok1 : TPok n29294 P29294 inV29294 tp1 :=
  ⟨onE_of_intZ 29294 _ _ rfl, nd_ofZ 29294 _ rfl rfl rfl,
   hc_of_intZ 29294 P29294 _ (PtCert.mkQ (291) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (38) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 1169344
def tp2 : TP := ⟨PtCert.mkQ (1169344) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (1264087440) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, true]⟩, ⟨false, [true, false, false]⟩⟩
theorem ok2 : TPok n29294 P29294 inV29294 tp2 :=
  ⟨onE_of_intZ 29294 _ _ rfl, nd_ofZ 29294 _ rfl rfl rfl,
   hc_of_intZ 29294 P29294 _ (PtCert.mkQ (88) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (755) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -45602/9
def tp3 : TP := ⟨PtCert.mkQ (-45602) 9 (Nat.succ_pos 8) (-1) (5067) rfl, PtCert.mkQ (55452032) 27 (Nat.succ_pos 26) (-1) (2053779) rfl, ⟨true, [true, false, false]⟩, ⟨true, [true, false, true]⟩⟩
theorem ok3 : TPok n29294 P29294 inV29294 tp3 :=
  ⟨onE_of_intZ 29294 _ _ rfl, nd_ofZ 29294 _ rfl rfl rfl,
   hc_of_intZ 29294 P29294 _ (PtCert.mkQ (151) 3 (Nat.succ_pos 2) (1) (-50) rfl) (PtCert.mkQ (32) 3 (Nat.succ_pos 2) (-1) (11) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 769986/25
def tp4 : TP := ⟨PtCert.mkQ (769986) 25 (Nat.succ_pos 24) (-9) (277195) rfl, PtCert.mkQ (-208653984) 125 (Nat.succ_pos 124) (39) (-65100043) rfl, ⟨false, [true, true, false]⟩, ⟨false, [false, false, false]⟩⟩
theorem ok4 : TPok n29294 P29294 inV29294 tp4 :=
  ⟨onE_of_intZ 29294 _ _ rfl, nd_ofZ 29294 _ rfl rfl rfl,
   hc_of_intZ 29294 P29294 _ (PtCert.mkQ (63) 5 (Nat.succ_pos 4) (2) (-25) rfl) (PtCert.mkQ (194) 5 (Nat.succ_pos 4) (-1) (39) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP29294

#print axioms TP29294.beqB_eq
#print axioms TP29294.vtor29294
#print axioms TP29294.inv_of_chk
#print axioms TP29294.ne_ofNat
#print axioms TP29294.ok1
#print axioms TP29294.ok2
#print axioms TP29294.ok3
#print axioms TP29294.ok4
