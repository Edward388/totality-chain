/-
  bsd/TransPts.lean — T39 (goal G289e-6f): the five translation points of E_42486, one per first-coordinate bit of a
  descent class: Q0 ~ (−1, −42486) (T0 + 2G1), Q1 = G1 ~ (2, 3), Q2 = G2 ~ (3, 438), Q3 ~ (73, 97) (G2 + G3 + T0),
  Q4 ~ (97, 7081) (G1 + G3 + T0 + T1)  (exact coordinates from tools/g289e6_pts.py, a computing tool only).
  Each point is a reduced fraction with a Bezout certificate; the curve equation and the class (x = c₁·s², x − n = c₂·r²)
  are integer identities checked by rfl.  Also: the points are nondegenerate (x, x − n, x + n ≠ 0).
  Lean 4 core plus bsd/PtCert.
-/
import bsd.PtCert
import bsd.TransStep2

namespace TransPts
open LibRat QModel QCls B5S TransStep PtCert

/-- zero test by pattern matching (Int's `==` brings propext, Classical.choice, Quot.sound) -/
def isZ : Int → Bool
  | Int.ofNat 0 => true
  | Int.ofNat (_ + 1) => false
  | Int.negSucc _ => false

theorem nz : ∀ (m : Int), isZ m = false → m ≠ 0
  | Int.ofNat 0, h, _ => Bool.noConfusion h
  | Int.ofNat (_ + 1), _, h0 => Nat.noConfusion (Int.ofNat.inj h0)
  | Int.negSucc _, _, h0 => Int.noConfusion h0

theorem nd_of (x : Q) (h0 : isZ x.num = false)
    (h1 : isZ (x.num * Int.ofNat 1 + -42486 * Int.ofNat x.den) = false)
    (h2 : isZ (x.num * Int.ofNat 1 + - -42486 * Int.ofNat x.den) = false) : ND x := by
  refine ⟨TransStep2.ne_of_num (nz _ h0), ?_, ?_⟩
  · rw [e_n x]; exact normQ_ne_zero _ (nz _ h1)
  · rw [e_mn x]; exact normQ_ne_zero _ (nz _ h2)

-- Q0: x = -25226610689748562704/3081769222279225, class (-1, -42486)
def Q0x : Q := PtCert.mkQ (-25226610689748562704) 3081769222279225 (Nat.succ_pos 3081769222279224) (-1435139023492231) (11747697773595383545) rfl
def Q0y : Q := PtCert.mkQ (-645299232094282440608603314344) 171080365848303878694125 (Nat.succ_pos 171080365848303878694124) (51954696241947787453504) (-195968283223968771814891198747) rfl
def Q0s : Q := PtCert.mkQ (5022609948) 55513685 (Nat.succ_pos 55513684) (-22183233) (2007031721) rfl
def Q0r : Q := PtCert.mkQ (60626167) 55513685 (Nat.succ_pos 55513684) (6072453) (-6631690) rfl
def Q0b1 : B5 := ⟨true, false, false, false, false⟩
def Q0b2 : B5 := ⟨true, true, true, true, true⟩
theorem Q0_on : OnE Q0x Q0y := onE_of_int _ _ rfl
theorem Q0_nd : ND Q0x := nd_of _ rfl rfl rfl
theorem Q0_hc : HC Q0x Q0b1 Q0b2 :=
  hc_of_int Q0x Q0s Q0r Q0b1 Q0b2 (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl

-- Q1: x = 46818/1, class (2, 3)
def Q1x : Q := PtCert.mkQ (46818) 1 (Nat.succ_pos 0) (0) (1) rfl
def Q1y : Q := PtCert.mkQ (4255848) 1 (Nat.succ_pos 0) (0) (1) rfl
def Q1s : Q := PtCert.mkQ (153) 1 (Nat.succ_pos 0) (0) (1) rfl
def Q1r : Q := PtCert.mkQ (38) 1 (Nat.succ_pos 0) (0) (1) rfl
def Q1b1 : B5 := ⟨false, true, false, false, false⟩
def Q1b2 : B5 := ⟨false, false, true, false, false⟩
theorem Q1_on : OnE Q1x Q1y := onE_of_int _ _ rfl
theorem Q1_nd : ND Q1x := nd_of _ rfl rfl rfl
theorem Q1_hc : HC Q1x Q1b1 Q1b2 :=
  hc_of_int Q1x Q1s Q1r Q1b1 Q1b2 (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl

-- Q2: x = 63948/1, class (3, 438)
def Q2x : Q := PtCert.mkQ (63948) 1 (Nat.succ_pos 0) (0) (1) rfl
def Q2y : Q := PtCert.mkQ (12086172) 1 (Nat.succ_pos 0) (0) (1) rfl
def Q2s : Q := PtCert.mkQ (146) 1 (Nat.succ_pos 0) (0) (1) rfl
def Q2r : Q := PtCert.mkQ (7) 1 (Nat.succ_pos 0) (0) (1) rfl
def Q2b1 : B5 := ⟨false, false, true, false, false⟩
def Q2b2 : B5 := ⟨false, true, true, true, false⟩
theorem Q2_on : OnE Q2x Q2y := onE_of_int _ _ rfl
theorem Q2_nd : ND Q2x := nd_of _ rfl rfl rfl
theorem Q2_hc : HC Q2x Q2b1 Q2b2 :=
  hc_of_int Q2x Q2s Q2r Q2b1 Q2b2 (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl

-- Q3: x = 69021573073/1597696, class (73, 97)
def Q3x : Q := PtCert.mkQ (69021573073) 1597696 (Nat.succ_pos 1597695) (700465) (-30260572839) rfl
def Q3y : Q := PtCert.mkQ (3284753428036583) 2019487744 (Nat.succ_pos 2019487743) (6330327) (-10296454323935) rfl
def Q3s : Q := PtCert.mkQ (30749) 1264 (Nat.succ_pos 1263) (101) (-2457) rfl
def Q3r : Q := PtCert.mkQ (3431) 1264 (Nat.succ_pos 1263) (7) (-19) rfl
def Q3b1 : B5 := ⟨false, false, false, true, false⟩
def Q3b2 : B5 := ⟨false, false, false, false, true⟩
theorem Q3_on : OnE Q3x Q3y := onE_of_int _ _ rfl
theorem Q3_nd : ND Q3x := nd_of _ rfl rfl rfl
theorem Q3_hc : HC Q3x Q3b1 Q3b2 :=
  hc_of_int Q3x Q3s Q3r Q3b1 Q3b2 (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl

-- Q4: x = 204723290784313/93470224, class (97, 7081)
def Q4x : Q := PtCert.mkQ (204723290784313) 93470224 (Nat.succ_pos 93470223) (21854585) (-47867035815871) rfl
def Q4y : Q := PtCert.mkQ (2928661369751278591507) 903670125632 (Nat.succ_pos 903670125631) (-196060776165) (635404009705767798308) rfl
def Q4s : Q := PtCert.mkQ (1452773) 9668 (Nat.succ_pos 9667) (3641) (-547119) rfl
def Q4r : Q := PtCert.mkQ (168377) 9668 (Nat.succ_pos 9667) (-2527) (44010) rfl
def Q4b1 : B5 := ⟨false, false, false, false, true⟩
def Q4b2 : B5 := ⟨false, false, false, true, true⟩
theorem Q4_on : OnE Q4x Q4y := onE_of_int _ _ rfl
theorem Q4_nd : ND Q4x := nd_of _ rfl rfl rfl
theorem Q4_hc : HC Q4x Q4b1 Q4b2 :=
  hc_of_int Q4x Q4s Q4r Q4b1 Q4b2 (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl

end TransPts

#print axioms TransPts.isZ
#print axioms TransPts.nz
#print axioms TransPts.nd_of
#print axioms TransPts.Q0_on
#print axioms TransPts.Q0_nd
#print axioms TransPts.Q0_hc
#print axioms TransPts.Q1_on
#print axioms TransPts.Q1_nd
#print axioms TransPts.Q1_hc
#print axioms TransPts.Q2_on
#print axioms TransPts.Q2_nd
#print axioms TransPts.Q2_hc
#print axioms TransPts.Q3_on
#print axioms TransPts.Q3_nd
#print axioms TransPts.Q3_hc
#print axioms TransPts.Q4_on
#print axioms TransPts.Q4_nd
#print axioms TransPts.Q4_hc
