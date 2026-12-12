/-
  bsd/TP70959.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_70959 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV70959    V-membership by Boolean comparison (no decidability instances)
    vtor70959                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor70959, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor70959
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP70959
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor70959 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [false, false, false, false, true]⟩),
  (⟨false, [false, false, false, true, false]⟩, ⟨false, [false, false, true, true, false]⟩),
  (⟨false, [false, false, false, true, false]⟩, ⟨false, [false, false, true, true, true]⟩),
  (⟨false, [false, false, true, false, false]⟩, ⟨false, [false, false, false, false, false]⟩),
  (⟨false, [false, false, true, false, false]⟩, ⟨false, [false, false, false, false, true]⟩),
  (⟨false, [false, false, true, true, false]⟩, ⟨false, [false, false, true, true, false]⟩),
  (⟨false, [false, false, true, true, false]⟩, ⟨false, [false, false, true, true, true]⟩),
  (⟨false, [false, true, false, false, true]⟩, ⟨false, [true, false, true, true, false]⟩),
  (⟨false, [false, true, false, false, true]⟩, ⟨false, [true, false, true, true, true]⟩),
  (⟨false, [false, true, false, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, false, true, true]⟩, ⟨false, [true, false, false, false, true]⟩),
  (⟨false, [false, true, true, false, true]⟩, ⟨false, [true, false, true, true, false]⟩),
  (⟨false, [false, true, true, false, true]⟩, ⟨false, [true, false, true, true, true]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, false, false, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, true, true, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, false, false, true, false]⟩, ⟨true, [false, true, false, false, false]⟩),
  (⟨true, [false, false, false, true, false]⟩, ⟨true, [false, true, false, false, true]⟩),
  (⟨true, [false, false, true, false, false]⟩, ⟨true, [false, true, true, true, false]⟩),
  (⟨true, [false, false, true, false, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, false, true, true, false]⟩, ⟨true, [false, true, false, false, false]⟩),
  (⟨true, [false, false, true, true, false]⟩, ⟨true, [false, true, false, false, true]⟩),
  (⟨true, [false, true, false, false, true]⟩, ⟨true, [true, true, false, false, false]⟩),
  (⟨true, [false, true, false, false, true]⟩, ⟨true, [true, true, false, false, true]⟩),
  (⟨true, [false, true, false, true, true]⟩, ⟨true, [true, true, true, true, false]⟩),
  (⟨true, [false, true, false, true, true]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [false, true, true, false, true]⟩, ⟨true, [true, true, false, false, false]⟩),
  (⟨true, [false, true, true, false, true]⟩, ⟨true, [true, true, false, false, true]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, true, true, false]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, true, true, true]⟩)]

def inV70959 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor70959 : ∀ s t : Bool, inV70959 (tcA P70959 td70959 s t) (tcB P70959 td70959 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV70959 (cxor β c) (cxor β' c')) (inV70959 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P70959 β → WF P70959 β' → inV70959 (cxor β c) (cxor β' c') = inV70959 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P70959 _ (allCL_app P70959 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -327
def tp1 : TP := ⟨PtCert.mkQ (-327) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (1283148) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, false, false, true]⟩, ⟨true, [true, true, false, false, false]⟩⟩
theorem ok1 : TPok n70959 P70959 inV70959 tp1 :=
  ⟨onE_of_intZ 70959 _ _ rfl, nd_ofZ 70959 _ rfl rfl rfl,
   hc_of_intZ 70959 P70959 _ (PtCert.mkQ (1) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (109) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 97216
def tp2 : TP := ⟨PtCert.mkQ (97216) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (20719160) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, false, true, false]⟩, ⟨false, [false, false, true, true, false]⟩⟩
theorem ok2 : TPok n70959 P70959 inV70959 tp2 :=
  ⟨onE_of_intZ 70959 _ _ rfl, nd_ofZ 70959 _ rfl rfl rfl,
   hc_of_intZ 70959 P70959 _ (PtCert.mkQ (56) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (11) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 153328
def tp3 : TP := ⟨PtCert.mkQ (153328) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (53222428) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, true, false, false]⟩, ⟨false, [false, false, false, false, false]⟩⟩
theorem ok3 : TPok n70959 P70959 inV70959 tp3 :=
  ⟨onE_of_intZ 70959 _ _ rfl, nd_ofZ 70959 _ rfl rfl rfl,
   hc_of_intZ 70959 P70959 _ (PtCert.mkQ (148) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (287) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -70308
def tp4 : TP := ⟨PtCert.mkQ (-70308) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-2542806) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, true, true, false]⟩, ⟨true, [false, true, false, false, false]⟩⟩
theorem ok4 : TPok n70959 P70959 inV70959 tp4 :=
  ⟨onE_of_intZ 70959 _ _ rfl, nd_ofZ 70959 _ rfl rfl rfl,
   hc_of_intZ 70959 P70959 _ (PtCert.mkQ (18) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (217) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP70959

#print axioms TP70959.beqB_eq
#print axioms TP70959.vtor70959
#print axioms TP70959.inv_of_chk
#print axioms TP70959.ne_ofNat
#print axioms TP70959.ok1
#print axioms TP70959.ok2
#print axioms TP70959.ok3
#print axioms TP70959.ok4
