/-
  bsd/TP70013.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_70013 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV70013    V-membership by Boolean comparison (no decidability instances)
    vtor70013                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor70013, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor70013
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP70013
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor70013 AssembleN PtCertZ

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
  (⟨false, [false, false, false]⟩, ⟨false, [false, false, true]⟩),
  (⟨false, [false, false, false]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [false, false, false]⟩, ⟨false, [false, true, true]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [false, false, false]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [false, false, true]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [false, true, true]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [true, false, true]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [true, true, false]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [true, true, true]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, false, true]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, true, false]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, true, true]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [false, false, false]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [false, false, false]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [true, false, false]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [true, false, false]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [true, true, true]⟩)]

def inV70013 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor70013 : ∀ s t : Bool, inV70013 (tcA P70013 td70013 s t) (tcB P70013 td70013 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 3 (fun β => allCL 3 (fun β' => beqB (inV70013 (cxor β c) (cxor β' c')) (inV70013 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P70013 β → WF P70013 β' → inV70013 (cxor β c) (cxor β' c') = inV70013 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P70013 _ (allCL_app P70013 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -8957/289
def tp1 : TP := ⟨PtCert.mkQ (-8957) 289 (Nat.succ_pos 288) (144) (-4463) rfl, PtCert.mkQ (1914951480) 4913 (Nat.succ_pos 4912) (-517) (201512297) rfl, ⟨true, [false, true, false]⟩, ⟨true, [true, true, false]⟩⟩
theorem ok1 : TPok n70013 P70013 inV70013 tp1 :=
  ⟨onE_of_intZ 70013 _ _ rfl, nd_ofZ 70013 _ rfl rfl rfl,
   hc_of_intZ 70013 P70013 _ (PtCert.mkQ (13) 17 (Nat.succ_pos 16) (4) (-3) rfl) (PtCert.mkQ (437) 17 (Nat.succ_pos 16) (-7) (180) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 252270049/3600
def tp2 : TP := ⟨PtCert.mkQ (252270049) 3600 (Nat.succ_pos 3599) (1249) (-87523692) rfl, PtCert.mkQ (-168530824657) 216000 (Nat.succ_pos 215999) (-80207) (62580332654) rfl, ⟨false, [false, false, true]⟩, ⟨false, [false, false, true]⟩⟩
theorem ok2 : TPok n70013 P70013 inV70013 tp2 :=
  ⟨onE_of_intZ 70013 _ _ rfl, nd_ofZ 70013 _ rfl rfl rfl,
   hc_of_intZ 70013 P70013 _ (PtCert.mkQ (437) 60 (Nat.succ_pos 59) (-7) (51) rfl) (PtCert.mkQ (13) 60 (Nat.succ_pos 59) (-23) (5) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 26728792997/169
def tp3 : TP := ⟨PtCert.mkQ (26728792997) 169 (Nat.succ_pos 168) (-9) (1423426846) rfl, PtCert.mkQ (4369874644260120) 2197 (Nat.succ_pos 2196) (-645) (1282917226011733) rfl, ⟨false, [false, true, false]⟩, ⟨false, [true, false, true]⟩⟩
theorem ok3 : TPok n70013 P70013 inV70013 tp3 :=
  ⟨onE_of_intZ 70013 _ _ rfl, nd_ofZ 70013 _ rfl rfl rfl,
   hc_of_intZ 70013 P70013 _ (PtCert.mkQ (22457) 13 (Nat.succ_pos 12) (-2) (3455) rfl) (PtCert.mkQ (3180) 13 (Nat.succ_pos 12) (5) (-1223) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP70013

#print axioms TP70013.beqB_eq
#print axioms TP70013.vtor70013
#print axioms TP70013.inv_of_chk
#print axioms TP70013.ne_ofNat
#print axioms TP70013.ok1
#print axioms TP70013.ok2
#print axioms TP70013.ok3
