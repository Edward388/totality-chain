/-
  bsd/TP145439.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_145439 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV145439    V-membership by Boolean comparison (no decidability instances)
    vtor145439                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor145439, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor145439
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP145439
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor145439 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, true]⟩)]

def inV145439 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor145439 : ∀ s t : Bool, inV145439 (tcA P145439 td145439 s t) (tcB P145439 td145439 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV145439 (cxor β c) (cxor β' c')) (inV145439 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P145439 β → WF P145439 β' → inV145439 (cxor β c) (cxor β' c') = inV145439 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P145439 _ (allCL_app P145439 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -19663/16
def tp1 : TP := ⟨PtCert.mkQ (-19663) 16 (Nat.succ_pos 15) (-1) (1229) rfl, PtCert.mkQ (326294871) 64 (Nat.succ_pos 63) (-25) (127458934) rfl, ⟨true, [false, true, false, false]⟩, ⟨true, [false, true, false, false]⟩⟩
theorem ok1 : TPok n145439 P145439 inV145439 tp1 :=
  ⟨onE_of_intZ 145439 _ _ rfl, nd_ofZ 145439 _ rfl rfl rfl,
   hc_of_intZ 145439 P145439 _ (PtCert.mkQ (53) 4 (Nat.succ_pos 3) (1) (-13) rfl) (PtCert.mkQ (579) 4 (Nat.succ_pos 3) (-1) (145) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -42677775/529
def tp2 : TP := ⟨PtCert.mkQ (-42677775) 529 (Nat.succ_pos 528) (99) (-7986956) rfl, PtCert.mkQ (418199923680) 12167 (Nat.succ_pos 12166) (-2213) (76064472023) rfl, ⟨true, [false, false, true, false]⟩, ⟨true, [true, true, false, false]⟩⟩
theorem ok2 : TPok n145439 P145439 inV145439 tp2 :=
  ⟨onE_of_intZ 145439 _ _ rfl, nd_ofZ 145439 _ rfl rfl rfl,
   hc_of_intZ 145439 P145439 _ (PtCert.mkQ (735) 23 (Nat.succ_pos 22) (-1) (32) rfl) (PtCert.mkQ (2923) 23 (Nat.succ_pos 22) (-11) (1398) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -57026816/1369
def tp3 : TP := ⟨PtCert.mkQ (-57026816) 1369 (Nat.succ_pos 1368) (138) (-5748503) rfl, PtCert.mkQ (-1440579996240) 50653 (Nat.succ_pos 50652) (7325) (-208324254683) rfl, ⟨true, [false, true, false, true]⟩, ⟨true, [false, true, false, false]⟩⟩
theorem ok3 : TPok n145439 P145439 inV145439 tp3 :=
  ⟨onE_of_intZ 145439 _ _ rfl, nd_ofZ 145439 _ rfl rfl rfl,
   hc_of_intZ 145439 P145439 _ (PtCert.mkQ (176) 37 (Nat.succ_pos 36) (4) (-19) rfl) (PtCert.mkQ (6049) 37 (Nat.succ_pos 36) (-2) (327) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 2890641679/11025
def tp4 : TP := ⟨PtCert.mkQ (2890641679) 11025 (Nat.succ_pos 11024) (5044) (-1322484955) rfl, PtCert.mkQ (129311724389408) 1157625 (Nat.succ_pos 1157624) (283697) (-31690183154391) rfl, ⟨false, [false, false, true, false]⟩, ⟨false, [true, false, true, true]⟩⟩
theorem ok4 : TPok n145439 P145439 inV145439 tp4 :=
  ⟨onE_of_intZ 145439 _ _ rfl, nd_ofZ 145439 _ rfl rfl rfl,
   hc_of_intZ 145439 P145439 _ (PtCert.mkQ (6049) 105 (Nat.succ_pos 104) (-41) (2362) rfl) (PtCert.mkQ (176) 105 (Nat.succ_pos 104) (-34) (57) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP145439

#print axioms TP145439.beqB_eq
#print axioms TP145439.vtor145439
#print axioms TP145439.inv_of_chk
#print axioms TP145439.ne_ofNat
#print axioms TP145439.ok1
#print axioms TP145439.ok2
#print axioms TP145439.ok3
#print axioms TP145439.ok4
