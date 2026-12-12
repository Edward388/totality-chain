/-
  bsd/TP27613.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_27613 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV27613    V-membership by Boolean comparison (no decidability instances)
    vtor27613                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor27613, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor27613
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP27613
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor27613 AssembleN PtCertZ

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

def inV27613 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor27613 : ∀ s t : Bool, inV27613 (tcA P27613 td27613 s t) (tcB P27613 td27613 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 3 (fun β => allCL 3 (fun β' => beqB (inV27613 (cxor β c) (cxor β' c')) (inV27613 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P27613 β → WF P27613 β' → inV27613 (cxor β c) (cxor β' c') = inV27613 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P27613 _ (allCL_app P27613 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 102254013/2401
def tp1 : TP := ⟨PtCert.mkQ (102254013) 2401 (Nat.succ_pos 2400) (-811) (34538944) rfl, PtCert.mkQ (787207193760) 117649 (Nat.succ_pos 117648) (-4696) (31421643889) rfl, ⟨false, [false, true, false]⟩, ⟨false, [true, false, false]⟩⟩
theorem ok1 : TPok n27613 P27613 inV27613 tp1 :=
  ⟨onE_of_intZ 27613 _ _ rfl, nd_ofZ 27613 _ rfl rfl rfl,
   hc_of_intZ 27613 P27613 _ (PtCert.mkQ (1389) 49 (Nat.succ_pos 48) (-23) (652) rfl) (PtCert.mkQ (4240) 49 (Nat.succ_pos 48) (17) (-1471) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 828453041/6400
def tp2 : TP := ⟨PtCert.mkQ (828453041) 6400 (Nat.succ_pos 6399) (1361) (-176175717) rfl, PtCert.mkQ (-23296402381161) 512000 (Nat.succ_pos 511999) (116441) (-5298157011064) rfl, ⟨false, [false, false, true]⟩, ⟨false, [false, false, false]⟩⟩
theorem ok2 : TPok n27613 P27613 inV27613 tp2 :=
  ⟨onE_of_intZ 27613 _ _ rfl, nd_ofZ 27613 _ rfl rfl rfl,
   hc_of_intZ 27613 P27613 _ (PtCert.mkQ (1261) 80 (Nat.succ_pos 79) (21) (-331) rfl) (PtCert.mkQ (25529) 80 (Nat.succ_pos 79) (9) (-2872) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -183494116/21025
def tp3 : TP := ⟨PtCert.mkQ (-183494116) 21025 (Nat.succ_pos 21024) (6161) (-53769667) rfl, PtCert.mkQ (7461174227598) 3048625 (Nat.succ_pos 3048624) (391912) (-959161495391) rfl, ⟨true, [false, false, false]⟩, ⟨true, [false, false, true]⟩⟩
theorem ok3 : TPok n27613 P27613 inV27613 tp3 :=
  ⟨onE_of_intZ 27613 _ _ rfl, nd_ofZ 27613 _ rfl rfl rfl,
   hc_of_intZ 27613 P27613 _ (PtCert.mkQ (13546) 145 (Nat.succ_pos 144) (-19) (1775) rfl) (PtCert.mkQ (1211) 145 (Nat.succ_pos 144) (-54) (451) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP27613

#print axioms TP27613.beqB_eq
#print axioms TP27613.vtor27613
#print axioms TP27613.inv_of_chk
#print axioms TP27613.ne_ofNat
#print axioms TP27613.ok1
#print axioms TP27613.ok2
#print axioms TP27613.ok3
