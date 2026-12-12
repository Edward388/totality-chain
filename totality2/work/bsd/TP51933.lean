/-
  bsd/TP51933.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_51933 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV51933    V-membership by Boolean comparison (no decidability instances)
    vtor51933                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor51933, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor51933
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP51933
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor51933 AssembleN PtCertZ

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
  (⟨false, [false, false, true, false]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, true]⟩)]

def inV51933 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor51933 : ∀ s t : Bool, inV51933 (tcA P51933 td51933 s t) (tcB P51933 td51933 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV51933 (cxor β c) (cxor β' c')) (inV51933 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P51933 β → WF P51933 β' → inV51933 (cxor β c) (cxor β' c') = inV51933 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P51933 _ (allCL_app P51933 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 53067
def tp1 : TP := ⟨PtCert.mkQ (53067) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (2513700) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false, false]⟩, ⟨false, [true, false, true, false]⟩⟩
theorem ok1 : TPok n51933 P51933 inV51933 tp1 :=
  ⟨onE_of_intZ 51933 _ _ rfl, nd_ofZ 51933 _ rfl rfl rfl,
   hc_of_intZ 51933 P51933 _ (PtCert.mkQ (133) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (9) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 43277500/9
def tp2 : TP := ⟨PtCert.mkQ (43277500) 9 (Nat.succ_pos 8) (1) (-4808611) rfl, PtCert.mkQ (-284687184950) 27 (Nat.succ_pos 26) (-1) (10543969813) rfl, ⟨false, [false, false, true, true]⟩, ⟨false, [false, false, true, false]⟩⟩
theorem ok2 : TPok n51933 P51933 inV51933 tp2 :=
  ⟨onE_of_intZ 51933 _ _ rfl, nd_ofZ 51933 _ rfl rfl rfl,
   hc_of_intZ 51933 P51933 _ (PtCert.mkQ (50) 3 (Nat.succ_pos 2) (-1) (17) rfl) (PtCert.mkQ (2473) 3 (Nat.succ_pos 2) (1) (-824) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -151725/529
def tp3 : TP := ⟨PtCert.mkQ (-151725) 529 (Nat.succ_pos 528) (-27) (7744) rfl, PtCert.mkQ (10700917920) 12167 (Nat.succ_pos 12166) (-606) (532979063) rfl, ⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, false]⟩⟩
theorem ok3 : TPok n51933 P51933 inV51933 tp3 :=
  ⟨onE_of_intZ 51933 _ _ rfl, nd_ofZ 51933 _ rfl rfl rfl,
   hc_of_intZ 51933 P51933 _ (PtCert.mkQ (85) 23 (Nat.succ_pos 22) (-10) (37) rfl) (PtCert.mkQ (811) 23 (Nat.succ_pos 22) (4) (-141) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -18347187/361
def tp4 : TP := ⟨PtCert.mkQ (-18347187) 361 (Nat.succ_pos 360) (-159) (8080894) rfl, PtCert.mkQ (16512468300) 6859 (Nat.succ_pos 6858) (2374) (-5715206261) rfl, ⟨true, [false, true, false, false]⟩, ⟨true, [true, true, false, true]⟩⟩
theorem ok4 : TPok n51933 P51933 inV51933 tp4 :=
  ⟨onE_of_intZ 51933 _ _ rfl, nd_ofZ 51933 _ rfl rfl rfl,
   hc_of_intZ 51933 P51933 _ (PtCert.mkQ (2473) 19 (Nat.succ_pos 18) (-6) (781) rfl) (PtCert.mkQ (50) 19 (Nat.succ_pos 18) (8) (-21) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP51933

#print axioms TP51933.beqB_eq
#print axioms TP51933.vtor51933
#print axioms TP51933.inv_of_chk
#print axioms TP51933.ne_ofNat
#print axioms TP51933.ok1
#print axioms TP51933.ok2
#print axioms TP51933.ok3
#print axioms TP51933.ok4
