/-
  bsd/TP123222.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_123222 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV123222    V-membership by Boolean comparison (no decidability instances)
    vtor123222                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor123222, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor123222
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP123222
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor123222 AssembleN PtCertZ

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
  (⟨false, [false, false, false, true]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [false, true, false, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, true, true, true]⟩),
  (⟨false, [true, false, false, false]⟩, ⟨false, [false, true, true, true]⟩),
  (⟨false, [true, false, false, true]⟩, ⟨false, [true, true, false, true]⟩),
  (⟨false, [true, false, true, false]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [true, false, true, true]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [true, true, false, false]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [true, true, false, true]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, false, true, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [false, false, false, false]⟩),
  (⟨true, [true, false, false, false]⟩, ⟨true, [true, false, false, false]⟩),
  (⟨true, [true, false, false, true]⟩, ⟨true, [false, false, true, false]⟩),
  (⟨true, [true, false, true, false]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [true, false, true, true]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [true, true, false, false]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [true, true, false, true]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, true]⟩)]

def inV123222 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor123222 : ∀ s t : Bool, inV123222 (tcA P123222 td123222 s t) (tcB P123222 td123222 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV123222 (cxor β c) (cxor β' c')) (inV123222 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P123222 β → WF P123222 β' → inV123222 (cxor β c) (cxor β' c') = inV123222 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P123222 _ (allCL_app P123222 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -528
def tp1 : TP := ⟨PtCert.mkQ (-528) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (2831400) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, true, false]⟩, ⟨true, [true, false, true, false]⟩⟩
theorem ok1 : TPok n123222 P123222 inV123222 tp1 :=
  ⟨onE_of_intZ 123222 _ _ rfl, nd_ofZ 123222 _ rfl rfl rfl,
   hc_of_intZ 123222 P123222 _ (PtCert.mkQ (4) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (75) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 115027737/4
def tp2 : TP := ⟨PtCert.mkQ (115027737) 4 (Nat.succ_pos 3) (1) (-28756934) rfl, PtCert.mkQ (1233672479325) 8 (Nat.succ_pos 7) (-3) (462627179747) rfl, ⟨false, [false, true, true, false]⟩, ⟨false, [false, true, false, true]⟩⟩
theorem ok2 : TPok n123222 P123222 inV123222 tp2 :=
  ⟨onE_of_intZ 123222 _ _ rfl, nd_ofZ 123222 _ rfl rfl rfl,
   hc_of_intZ 123222 P123222 _ (PtCert.mkQ (1867) 2 (Nat.succ_pos 1) (1) (-933) rfl) (PtCert.mkQ (143) 2 (Nat.succ_pos 1) (1) (-71) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 39436914/25
def tp3 : TP := ⟨PtCert.mkQ (39436914) 25 (Nat.succ_pos 24) (9) (-14197289) rfl, PtCert.mkQ (246902427288) 125 (Nat.succ_pos 124) (-23) (45430046621) rfl, ⟨false, [true, true, true, false]⟩, ⟨false, [false, false, true, false]⟩⟩
theorem ok3 : TPok n123222 P123222 inV123222 tp3 :=
  ⟨onE_of_intZ 123222 _ _ rfl, nd_ofZ 123222 _ rfl rfl rfl,
   hc_of_intZ 123222 P123222 _ (PtCert.mkQ (773) 5 (Nat.succ_pos 4) (2) (-309) rfl) (PtCert.mkQ (1818) 5 (Nat.succ_pos 4) (2) (-727) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -1862982/169
def tp4 : TP := ⟨PtCert.mkQ (-1862982) 169 (Nat.succ_pos 168) (-16) (176377) rfl, PtCert.mkQ (28309644000) 2197 (Nat.succ_pos 2196) (-740) (9535337533) rfl, ⟨true, [true, false, true, false]⟩, ⟨true, [false, true, false, false]⟩⟩
theorem ok4 : TPok n123222 P123222 inV123222 tp4 :=
  ⟨onE_of_intZ 123222 _ _ rfl, nd_ofZ 123222 _ rfl rfl rfl,
   hc_of_intZ 123222 P123222 _ (PtCert.mkQ (291) 13 (Nat.succ_pos 12) (-5) (112) rfl) (PtCert.mkQ (2750) 13 (Nat.succ_pos 12) (2) (-423) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 5: x = 21003750/169
def tp5 : TP := ⟨PtCert.mkQ (21003750) 169 (Nat.succ_pos 168) (79) (-9818321) rfl, PtCert.mkQ (-12548480400) 2197 (Nat.succ_pos 2196) (-220) (1256561533) rfl, ⟨false, [true, false, false, true]⟩, ⟨false, [true, true, false, true]⟩⟩
theorem ok5 : TPok n123222 P123222 inV123222 tp5 :=
  ⟨onE_of_intZ 123222 _ _ rfl, nd_ofZ 123222 _ rfl rfl rfl,
   hc_of_intZ 123222 P123222 _ (PtCert.mkQ (75) 13 (Nat.succ_pos 12) (4) (-23) rfl) (PtCert.mkQ (4) 13 (Nat.succ_pos 12) (-3) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP123222

#print axioms TP123222.beqB_eq
#print axioms TP123222.vtor123222
#print axioms TP123222.inv_of_chk
#print axioms TP123222.ne_ofNat
#print axioms TP123222.ok1
#print axioms TP123222.ok2
#print axioms TP123222.ok3
#print axioms TP123222.ok4
#print axioms TP123222.ok5
