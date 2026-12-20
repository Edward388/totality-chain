/-
  T330 piece 1969. found/Pnp1969 -- the second part of the checker head (route (a)-2, concrete checker H10-m):
  HeadBL copies the item list start from a (R3 + 16 in the head) into b1 and b2 (R + 16 and QB) through the
  temporary Tm (copyL, Pnp1921), runs the zero node checks of all T slots (ZAllL, Pnp1964) and ends with the
  constant registers of cs (HL, Pnp1961). headB_run: the run either rejects at Nn or reaches the end at the
  state applyR cs z, where all zero node checks passed, b1 and b2 hold the list of a, the zero check registers
  are back in their start values, and every other register of z is the start value.

  HeadBL, headB_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1968

namespace Found.Pnp1969

set_option autoImplicit false

open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1921 (CodeAt)
open Found.Pnp1289 (rdL hcd')
open Found.Pnp1294 (rA)
open Found.Pnp1354 (allF)
open Found.Pnp1961 (HL hlen applyR)

def HeadBL (o a b1 b2 Tm k S G P D Nn Dz T : Nat) (Ps : Nat -> List Bool) (cs : List (Nat × List Bool)) : List IIns :=
  Found.Pnp1921.copyL o a b1 Tm (o + 12) ++ (Found.Pnp1921.copyL (o + 12) a b2 Tm (o + 24) ++
    (Found.Pnp1964.ZAllL (o + 24) k S G P D Nn Dz T Ps ++ HL cs))

theorem headB_run (xs : List (List Bool)) (q : List IIns) (o a b1 b2 Tm k S G P D Nn Dz T : Nat)
    (Ps : Nat -> List Bool) (cs : List (Nat × List Bool)) (h : CodeAt q o (HeadBL o a b1 b2 Tm k S G P D Nn Dz T Ps cs))
    (hDz : forall r, (Ps r).length + 40 = Dz)
    (hat : Nat.beq a Tm = false) (hb1t : Nat.beq b1 Tm = false) (hab1 : Nat.beq a b1 = false)
    (hb2t : Nat.beq b2 Tm = false) (hab2 : Nat.beq a b2 = false) (h21 : Nat.beq b2 b1 = false)
    (hDG : forall j, 1 <= j -> j <= 4 -> Nat.beq D (G + j) = false) (hSD : Nat.beq S D = false)
    (hSG : forall j, 1 <= j -> j <= 4 -> Nat.beq S (G + j) = false)
    (hPG : forall j, 1 <= j -> j <= 4 -> Nat.beq P (G + j) = false) (hPD : Nat.beq P D = false) (hPS : Nat.beq P S = false)
    (h1G : forall j, 1 <= j -> j <= 4 -> Nat.beq b1 (G + j) = false) (h1D : Nat.beq b1 D = false)
    (h1S : Nat.beq b1 S = false) (h1P : Nat.beq b1 P = false)
    (h2G : forall j, 1 <= j -> j <= 4 -> Nat.beq b2 (G + j) = false) (h2D : Nat.beq b2 D = false)
    (h2S : Nat.beq b2 S = false) (h2P : Nat.beq b2 P = false)
    (W : Nat) (la : List Bool) (x : Nat -> List Bool) (xa : x a = la) (xb1 : x b1 = []) (xb2 : x b2 = []) (xT : x Tm = [])
    (xS : x S = onesL W) (xG : forall j, 1 <= j -> j <= 4 -> x (G + j) = []) (xP : x P = []) (xD : x D = []) :
    Exists fun N => Exists fun y => IRuns xs q N o x Nn y \/
      Exists fun z => IRuns xs q N o x (o + 24 + Dz * T + hlen cs) (applyR cs z) /\
        (forall r, r < T -> allF (rdL xs k (binV (rA (Ps r) [])) W []) = true) /\
        z b1 = la /\ z b2 = la /\ z S = onesL W /\ (forall j, 1 <= j -> j <= 4 -> z (G + j) = []) /\ z P = [] /\
        z D = [] /\
        forall i, Nat.beq i b1 = false -> Nat.beq i b2 = false -> (forall j, 1 <= j -> j <= 4 -> Nat.beq i (G + j) = false) ->
          Nat.beq i D = false -> Nat.beq i S = false -> Nat.beq i P = false -> z i = x i := by
  have s0 := Found.Pnp1929.code_app q o _ _ h
  have r1 := Found.Pnp1929.code_eq q _ (o + 12) _ (by rw [Found.Pnp1963.len_CopyAt]) s0.2
  have s1 := Found.Pnp1929.code_app q (o + 12) _ _ r1
  have r2 := Found.Pnp1929.code_eq q _ (o + 24) _ (by rw [Found.Pnp1963.len_CopyAt]) s1.2
  have s2 := Found.Pnp1929.code_app q (o + 24) _ _ r2
  have r3 := Found.Pnp1929.code_eq q _ (o + 24 + Dz * T) _ (by rw [Found.Pnp1964.ZAllL_len (o + 24) k S G P D Nn Dz T Ps hDz]) s2.2
  obtain ⟨N1, y1, R1, y1b, k1⟩ := Found.Pnp1440.cp1 xs q o a b1 Tm (o + 12) (Found.Pnp1921.copy_of_code q o a b1 Tm (o + 12) s0.1)
    hat hb1t hab1 la x xa xb1 xT
  obtain ⟨N2, y2, R2, y2b, k2⟩ := Found.Pnp1440.cp1 xs q (o + 12) a b2 Tm (o + 24)
    (Found.Pnp1921.copy_of_code q (o + 12) a b2 Tm (o + 24) s1.1) hat hb2t hab2 la y1 ((k1 a hab1).trans xa)
    ((k1 b2 h21).trans xb2) ((k1 Tm (hcd' Tm b1 hb1t)).trans xT)
  have kk : forall i, Nat.beq i b1 = false -> Nat.beq i b2 = false -> y2 i = x i := fun i p1 p2 => (k2 i p2).trans (k1 i p1)
  have hLp : forall r, (Ps r).length <= Dz := fun r => by
    rw [(hDz r).symm]; exact Nat.le_add_right _ 40
  obtain ⟨N3, z, _, hor⟩ := Found.Pnp1485.zall_run xs q (fun r => o + 24 + Dz * r) (fun r => o + 24 + Dz * r + (Ps r).length + 39)
    k S G P D Nn Ps T (Found.Pnp1964.ZAll_of_code q (o + 24) k S G P D Nn Dz T Ps hDz s2.1) hDG hSD hSG hPG hPD hPS W Dz hLp y2
    ((kk S (hcd' S b1 h1S) (hcd' S b2 h2S)).trans xS)
    ((kk _ (hcd' _ b1 (h1G 1 (Nat.le_refl 1) (Nat.le_of_ble_eq_true rfl))) (hcd' _ b2 (h2G 1 (Nat.le_refl 1) (Nat.le_of_ble_eq_true rfl)))).trans
      (xG 1 (Nat.le_refl 1) (Nat.le_of_ble_eq_true rfl)))
    ((kk _ (hcd' _ b1 (h1G 2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))) (hcd' _ b2 (h2G 2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))).trans
      (xG 2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
    ((kk _ (hcd' _ b1 (h1G 3 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))) (hcd' _ b2 (h2G 3 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))).trans
      (xG 3 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
    ((kk _ (hcd' _ b1 (h1G 4 (Nat.le_of_ble_eq_true rfl) (Nat.le_refl 4))) (hcd' _ b2 (h2G 4 (Nat.le_of_ble_eq_true rfl) (Nat.le_refl 4)))).trans
      (xG 4 (Nat.le_of_ble_eq_true rfl) (Nat.le_refl 4)))
    ((kk P (hcd' P b1 h1P) (hcd' P b2 h2P)).trans xP) ((kk D (hcd' D b1 h1D) (hcd' D b2 h2D)).trans xD) T (Nat.le_refl T)
  have R12 := iruns_seq xs q N1 N2 o (o + 12) (o + 24) x y1 y2 R1 R2
  cases hor with
  | inl F => exact ⟨_, z, Or.inl (iruns_seq xs q _ N3 o (o + 24) Nn x y2 z R12 F)⟩
  | inr OK =>
    obtain ⟨R3r, hall, zS, zG1, zG2, zG3, zG4, zP, zD, fz⟩ := OK
    have Rh := Found.Pnp1961.hl_run xs q cs (o + 24 + Dz * T) z r3
    have R123 := iruns_seq xs q _ N3 o (o + 24) (o + 24 + Dz * T) x y2 z R12 R3r
    refine ⟨_, applyR cs z, Or.inr ⟨z, iruns_seq xs q _ _ o _ _ x z _ R123 Rh, hall, ?_, ?_, zS, ?_, zP, zD, ?_⟩⟩
    · rw [fz b1 h1G h1D h1S h1P, k2 b1 (hcd' b1 b2 h21)]
      exact y1b
    · rw [fz b2 h2G h2D h2S h2P]
      exact y2b
    · intro j a1 a2
      cases j with
      | zero => exact absurd a1 (Nat.not_succ_le_zero 0)
      | succ j =>
        cases j with
        | zero => exact zG1
        | succ j =>
          cases j with
          | zero => exact zG2
          | succ j =>
            cases j with
            | zero => exact zG3
            | succ j =>
              cases j with
              | zero => exact zG4
              | succ j => exact absurd a2 (Nat.not_le_of_gt (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ j))))))
    · intro i p1 p2 g d s pp
      rw [fz i g d s pp]
      exact kk i p1 p2

end Found.Pnp1969

#print axioms Found.Pnp1969.HeadBL
#print axioms Found.Pnp1969.headB_run
