/-
  lang/ChordGroupTanA — LGL Shimura step, piece E10 (toward assoc_all: the degenerate positions of the tangent case
  (P + P) + R = P + (P + R)). On a curve nonsingular at its points of order 2 (lang/CancelFull), each coincidence of
  x-coordinates that blocks the general-position proof (lang/ChordGroupTanG) is one of: P + R = ±P, (P + P) + R = ±P,
  P + (P + R) = ±P, R + (−P) = ±P or ±(P + P), R = P + P. Each either forces R = O or P + R = O (c_T_P, c_PT_P,
  c_Q_negP), or moves R to −P, −2P, −3P (lang/ChordGroupTanS) or to 2P, 3P (the positions R = 2P, 3P, taken here as
  hypotheses hD2, hD3). Recovery of R by cancellation: r_from_T, r_from_Q, r_from_DR.
    r_from_T, r_from_Q, r_from_DR, c_T_P, c_PT_P, c_Q_negP, c_T_negP, c_DR_P, c_DR_negP, c_PT_negP, c_Q_negD, c_R_D, c_Q_P, c_Q_D
  Lean 4 core plus lang/ChordGroupTanS; proofs by rewriting, no axioms.
-/
import lang.ChordGroupTanS

namespace ChordGroupTanA

open DetChain LibRing ChordThird ChordPoint ChordRat TangentThird TangentPoint ChordGroup ChordGroupNeg AssocNeg

section
variable {R : Type} (K : CRing R)

/-- R = (P + R) + (−P). -/
theorem r_from_T (F : FD K) (a2 a4 a6 : R)
    (hns : ∀ x y : R, K.mul y y = gc K a2 a4 a6 x → F.isz (K.add y y) = true → F.isz (dg K a2 a4 x) = false)
    (P R0 : Pt R) (hP : OnC K a2 a4 a6 P) (hR : OnC K a2 a4 a6 R0) :
    R0 = padd K F a2 a4 (padd K F a2 a4 P R0) (pneg K P) := by
  have k := CancelFull.cancel_full K F a2 a4 a6 hns R0 P hR hP
  rw [add_comm K F a2 a4 a6 R0 P hR hP] at k
  exact k.symm

/-- R = (R + (−P)) + P. -/
theorem r_from_Q (F : FD K) (a2 a4 a6 : R)
    (hns : ∀ x y : R, K.mul y y = gc K a2 a4 a6 x → F.isz (K.add y y) = true → F.isz (dg K a2 a4 x) = false)
    (P R0 : Pt R) (hP : OnC K a2 a4 a6 P) (hR : OnC K a2 a4 a6 R0) :
    R0 = padd K F a2 a4 (padd K F a2 a4 R0 (pneg K P)) P := by
  have k := CancelFull.cancel_full K F a2 a4 a6 hns R0 (pneg K P) hR (on_neg K a2 a4 a6 P hP)
  rw [neg_neg K P] at k
  exact k.symm

/-- R = ((P + P) + R) + (−(P + P)). -/
theorem r_from_DR (F : FD K) (a2 a4 a6 : R)
    (hns : ∀ x y : R, K.mul y y = gc K a2 a4 a6 x → F.isz (K.add y y) = true → F.isz (dg K a2 a4 x) = false)
    (P R0 : Pt R) (hP : OnC K a2 a4 a6 P) (hR : OnC K a2 a4 a6 R0) :
    R0 = padd K F a2 a4 (padd K F a2 a4 (padd K F a2 a4 P P) R0) (pneg K (padd K F a2 a4 P P)) := by
  have hD := on_add K F a2 a4 a6 P P hP hP
  have k := CancelFull.cancel_full K F a2 a4 a6 hns R0 (padd K F a2 a4 P P) hR hD
  rw [add_comm K F a2 a4 a6 R0 (padd K F a2 a4 P P) hR hD] at k
  exact k.symm

/-- P + R = P forces R = O. -/
theorem c_T_P (F : FD K) (a2 a4 a6 : R)
    (hns : ∀ x y : R, K.mul y y = gc K a2 a4 a6 x → F.isz (K.add y y) = true → F.isz (dg K a2 a4 x) = false)
    (P R0 : Pt R) (hP : OnC K a2 a4 a6 P) (hR : OnC K a2 a4 a6 R0)
    (h : (padd K F a2 a4 P R0) = P) :
    R0 = Pt.O := by
  have k := r_from_T K F a2 a4 a6 hns P R0 hP hR
  rw [h, add_neg K F a2 a4 P] at k
  exact k

/-- P + (P + R) = P forces P + R = O. -/
theorem c_PT_P (F : FD K) (a2 a4 a6 : R)
    (hns : ∀ x y : R, K.mul y y = gc K a2 a4 a6 x → F.isz (K.add y y) = true → F.isz (dg K a2 a4 x) = false)
    (P R0 : Pt R) (hP : OnC K a2 a4 a6 P) (hR : OnC K a2 a4 a6 R0)
    (h : (padd K F a2 a4 P (padd K F a2 a4 P R0)) = P) :
    (padd K F a2 a4 P R0) = Pt.O := by
  have k := r_from_T K F a2 a4 a6 hns P (padd K F a2 a4 P R0) hP (on_add K F a2 a4 a6 P R0 hP hR)
  rw [h, add_neg K F a2 a4 P] at k
  exact k

/-- R + (−P) = −P forces R = O. -/
theorem c_Q_negP (F : FD K) (a2 a4 a6 : R)
    (hns : ∀ x y : R, K.mul y y = gc K a2 a4 a6 x → F.isz (K.add y y) = true → F.isz (dg K a2 a4 x) = false)
    (P R0 : Pt R) (hP : OnC K a2 a4 a6 P) (hR : OnC K a2 a4 a6 R0)
    (h : (padd K F a2 a4 R0 (pneg K P)) = (pneg K P)) :
    R0 = Pt.O := by
  have k := r_from_Q K F a2 a4 a6 hns P R0 hP hR
  rw [h, add_comm K F a2 a4 a6 (pneg K P) P (on_neg K a2 a4 a6 P hP) hP, add_neg K F a2 a4 P] at k
  exact k

/-- P + R = −P gives the tangent case (R = −2P). -/
theorem c_T_negP (F : FD K) (a2 a4 a6 : R)
    (hns : ∀ x y : R, K.mul y y = gc K a2 a4 a6 x → F.isz (K.add y y) = true → F.isz (dg K a2 a4 x) = false)
    (P R0 : Pt R) (hP : OnC K a2 a4 a6 P) (hR : OnC K a2 a4 a6 R0)
    (h : (padd K F a2 a4 P R0) = (pneg K P)) :
    (padd K F a2 a4 (padd K F a2 a4 P P) R0) = (padd K F a2 a4 P (padd K F a2 a4 P R0)) := by
  have k := r_from_T K F a2 a4 a6 hns P R0 hP hR
  rw [h, ← pneg_add K F a2 a4 P P] at k
  rw [k]
  exact ChordGroupTanS.tan_neg2P K F a2 a4 a6 hns P hP

/-- (P + P) + R = P gives the tangent case (R = −P). -/
theorem c_DR_P (F : FD K) (a2 a4 a6 : R)
    (hns : ∀ x y : R, K.mul y y = gc K a2 a4 a6 x → F.isz (K.add y y) = true → F.isz (dg K a2 a4 x) = false)
    (P R0 : Pt R) (hP : OnC K a2 a4 a6 P) (hR : OnC K a2 a4 a6 R0)
    (h : (padd K F a2 a4 (padd K F a2 a4 P P) R0) = P) :
    (padd K F a2 a4 (padd K F a2 a4 P P) R0) = (padd K F a2 a4 P (padd K F a2 a4 P R0)) := by
  have k := r_from_DR K F a2 a4 a6 hns P R0 hP hR
  rw [h, ChordGroupTanS.neg3 K F a2 a4 a6 hns P hP P hP] at k
  rw [k]
  exact ChordGroupTanS.tan_negP K F a2 a4 a6 hns P hP

/-- (P + P) + R = −P gives the tangent case (R = −3P). -/
theorem c_DR_negP (F : FD K) (a2 a4 a6 : R)
    (hns : ∀ x y : R, K.mul y y = gc K a2 a4 a6 x → F.isz (K.add y y) = true → F.isz (dg K a2 a4 x) = false)
    (P R0 : Pt R) (hP : OnC K a2 a4 a6 P) (hR : OnC K a2 a4 a6 R0)
    (h : (padd K F a2 a4 (padd K F a2 a4 P P) R0) = (pneg K P)) :
    (padd K F a2 a4 (padd K F a2 a4 P P) R0) = (padd K F a2 a4 P (padd K F a2 a4 P R0)) := by
  have k := r_from_DR K F a2 a4 a6 hns P R0 hP hR
  rw [h, ← pneg_add K F a2 a4 P (padd K F a2 a4 P P)] at k
  rw [k]
  exact ChordGroupTanS.tan_neg3P K F a2 a4 a6 hns P hP

/-- P + (P + R) = −P gives the tangent case (R = −3P). -/
theorem c_PT_negP (F : FD K) (a2 a4 a6 : R)
    (hns : ∀ x y : R, K.mul y y = gc K a2 a4 a6 x → F.isz (K.add y y) = true → F.isz (dg K a2 a4 x) = false)
    (P R0 : Pt R) (hP : OnC K a2 a4 a6 P) (hR : OnC K a2 a4 a6 R0)
    (h : (padd K F a2 a4 P (padd K F a2 a4 P R0)) = (pneg K P)) :
    (padd K F a2 a4 (padd K F a2 a4 P P) R0) = (padd K F a2 a4 P (padd K F a2 a4 P R0)) := by
  have hD := on_add K F a2 a4 a6 P P hP hP
  have kT := r_from_T K F a2 a4 a6 hns P (padd K F a2 a4 P R0) hP (on_add K F a2 a4 a6 P R0 hP hR)
  rw [h, ← pneg_add K F a2 a4 P P] at kT
  have k := r_from_T K F a2 a4 a6 hns P R0 hP hR
  rw [kT, ← pneg_add K F a2 a4 (padd K F a2 a4 P P) P, add_comm K F a2 a4 a6 (padd K F a2 a4 P P) P hD hP] at k
  rw [k]
  exact ChordGroupTanS.tan_neg3P K F a2 a4 a6 hns P hP

/-- R + (−P) = −(P + P) gives the tangent case (R = −P). -/
theorem c_Q_negD (F : FD K) (a2 a4 a6 : R)
    (hns : ∀ x y : R, K.mul y y = gc K a2 a4 a6 x → F.isz (K.add y y) = true → F.isz (dg K a2 a4 x) = false)
    (P R0 : Pt R) (hP : OnC K a2 a4 a6 P) (hR : OnC K a2 a4 a6 R0)
    (h : (padd K F a2 a4 R0 (pneg K P)) = (pneg K (padd K F a2 a4 P P))) :
    (padd K F a2 a4 (padd K F a2 a4 P P) R0) = (padd K F a2 a4 P (padd K F a2 a4 P R0)) := by
  have hD := on_add K F a2 a4 a6 P P hP hP
  have k := r_from_Q K F a2 a4 a6 hns P R0 hP hR
  rw [h, add_comm K F a2 a4 a6 (pneg K (padd K F a2 a4 P P)) P (on_neg K a2 a4 a6 (padd K F a2 a4 P P) hD) hP, ChordGroupTanS.neg3 K F a2 a4 a6 hns P hP P hP] at k
  rw [k]
  exact ChordGroupTanS.tan_negP K F a2 a4 a6 hns P hP

/-- R = P + P gives the tangent case from the position R = 2P. -/
theorem c_R_D (F : FD K) (a2 a4 : R) (P R0 : Pt R)
    (hD2 : (padd K F a2 a4 (padd K F a2 a4 P P) (padd K F a2 a4 P P)) = (padd K F a2 a4 P (padd K F a2 a4 P (padd K F a2 a4 P P)))) (h : R0 = (padd K F a2 a4 P P)) :
    (padd K F a2 a4 (padd K F a2 a4 P P) R0) = (padd K F a2 a4 P (padd K F a2 a4 P R0)) := by
  rw [h]
  exact hD2

/-- R + (−P) = P gives the tangent case from the position R = 2P. -/
theorem c_Q_P (F : FD K) (a2 a4 a6 : R)
    (hns : ∀ x y : R, K.mul y y = gc K a2 a4 a6 x → F.isz (K.add y y) = true → F.isz (dg K a2 a4 x) = false)
    (P R0 : Pt R) (hP : OnC K a2 a4 a6 P) (hR : OnC K a2 a4 a6 R0)
    (hD2 : (padd K F a2 a4 (padd K F a2 a4 P P) (padd K F a2 a4 P P)) = (padd K F a2 a4 P (padd K F a2 a4 P (padd K F a2 a4 P P)))) (h : (padd K F a2 a4 R0 (pneg K P)) = P) :
    (padd K F a2 a4 (padd K F a2 a4 P P) R0) = (padd K F a2 a4 P (padd K F a2 a4 P R0)) := by
  have k := r_from_Q K F a2 a4 a6 hns P R0 hP hR
  rw [h] at k
  rw [k]
  exact hD2

/-- R + (−P) = P + P gives the tangent case from the position R = 3P. -/
theorem c_Q_D (F : FD K) (a2 a4 a6 : R)
    (hns : ∀ x y : R, K.mul y y = gc K a2 a4 a6 x → F.isz (K.add y y) = true → F.isz (dg K a2 a4 x) = false)
    (P R0 : Pt R) (hP : OnC K a2 a4 a6 P) (hR : OnC K a2 a4 a6 R0)
    (hD3 : (padd K F a2 a4 (padd K F a2 a4 P P) (padd K F a2 a4 P (padd K F a2 a4 P P))) = (padd K F a2 a4 P (padd K F a2 a4 P (padd K F a2 a4 P (padd K F a2 a4 P P))))) (h : (padd K F a2 a4 R0 (pneg K P)) = (padd K F a2 a4 P P)) :
    (padd K F a2 a4 (padd K F a2 a4 P P) R0) = (padd K F a2 a4 P (padd K F a2 a4 P R0)) := by
  have hD := on_add K F a2 a4 a6 P P hP hP
  have k := r_from_Q K F a2 a4 a6 hns P R0 hP hR
  rw [h, add_comm K F a2 a4 a6 (padd K F a2 a4 P P) P hD hP] at k
  rw [k]
  exact hD3

end

end ChordGroupTanA

#print axioms ChordGroupTanA.r_from_T
#print axioms ChordGroupTanA.r_from_Q
#print axioms ChordGroupTanA.r_from_DR
#print axioms ChordGroupTanA.c_T_P
#print axioms ChordGroupTanA.c_PT_P
#print axioms ChordGroupTanA.c_Q_negP
#print axioms ChordGroupTanA.c_T_negP
#print axioms ChordGroupTanA.c_DR_P
#print axioms ChordGroupTanA.c_DR_negP
#print axioms ChordGroupTanA.c_PT_negP
#print axioms ChordGroupTanA.c_Q_negD
#print axioms ChordGroupTanA.c_R_D
#print axioms ChordGroupTanA.c_Q_P
#print axioms ChordGroupTanA.c_Q_D
