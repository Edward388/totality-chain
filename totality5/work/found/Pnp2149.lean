/-
  T330 piece 2149. found/Pnp2149 -- a zero field at a constant address (route (a)-2, concrete checker H10
  step (v), part (E6) F3). The header test asks that fixed fields of the witness string are all zero bits.
  ZFAt pushes the constant bits ps on the empty position register G + 3 (PushesAt, Pnp1343), reads w bits
  from there onto D with the width taken from the supply S (FldAtS, Pnp1337), clears G + 3 (Pnp861), and
  pops D while its bits are zero (zero_run, Pnp1354). zf_run: the run ends at tB (allF (rdL xs k (binV
  (rA ps [])) w [])) Y Nn, within zfB |ps| w steps, and when the field is zero every register is as it was.
  same5 turns agreement outside five registers and on them into agreement everywhere.

  ZFAt, zfB, same5, in4, tB_bsel, zf_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2148

namespace Found.Pnp2149

set_option autoImplicit false

open Found.Pnp774 (IIns binV inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp819 (ones)
open Found.Pnp1289 (rdL hcd')
open Found.Pnp1294 (rA)
open Found.Pnp1337 (FldAtS fldS_run)
open Found.Pnp1343 (PushesAt pushes_run len_rA' ones_le_len)
open Found.Pnp1354 (allF zero_run)
open Found.Pnp2123 (tB)
open Found.Pnp2125 (split)

/-- One zero test of a field at a constant address. -/
structure ZFAt (q : List IIns) (o k S G D : Nat) (ps : List Bool) (Y Nn : Nat) : Prop where
  pu : PushesAt q o (G + 3) ps
  rd : FldAtS q (o + ps.length) k S G D
  c3 : Found.Pnp861.ClrAt q (o + ps.length + 25) (G + 3) (o + ps.length + 26)
  zr : inthI q (o + ps.length + 26) = some (.base (.pop D Y (o + ps.length + 26) Nn))

def zfB (n w : Nat) : Nat := n + ((21 * w + 3 + 6 * n) + ((n + w + 1) + (w + 1)))

theorem same5 (A1 A2 A3 A4 A5 : Nat) (x y : Nat -> List Bool)
    (h : forall i, Nat.beq i A1 = false -> Nat.beq i A2 = false -> Nat.beq i A3 = false -> Nat.beq i A4 = false ->
      Nat.beq i A5 = false -> y i = x i)
    (e1 : y A1 = x A1) (e2 : y A2 = x A2) (e3 : y A3 = x A3) (e4 : y A4 = x A4) (e5 : y A5 = x A5) :
    forall i, y i = x i := fun i =>
  split i A1 (fun e => by rw [e]; exact e1) fun c1 =>
  split i A2 (fun e => by rw [e]; exact e2) fun c2 =>
  split i A3 (fun e => by rw [e]; exact e3) fun c3 =>
  split i A4 (fun e => by rw [e]; exact e4) fun c4 =>
  split i A5 (fun e => by rw [e]; exact e5) fun c5 => h i c1 c2 c3 c4 c5

theorem in4 (G i : Nat) (c1 : Nat.beq i (G + 1) = false) (c2 : Nat.beq i (G + 2) = false)
    (c3 : Nat.beq i (G + 3) = false) (c4 : Nat.beq i (G + 4) = false) :
    forall j, 1 <= j -> j <= 4 -> Nat.beq i (G + j) = false := by
  intro j lj uj
  cases j with
  | zero => exact absurd lj (Nat.not_succ_le_zero 0)
  | succ j =>
    cases j with
    | zero => exact c1
    | succ j =>
      cases j with
      | zero => exact c2
      | succ j =>
        cases j with
        | zero => exact c3
        | succ j =>
          cases j with
          | zero => exact c4
          | succ j => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
              (Nat.le_of_succ_le_succ uj)))) (Nat.not_succ_le_zero j)

theorem tB_bsel (b : Bool) (Y Nn : Nat) : Found.Pnp70.bsel b Y Nn = tB b Y Nn := by
  cases b with
  | false => rfl
  | true => rfl

theorem zf_run (xs : List (List Bool)) (q : List IIns) (o k S G D : Nat) (ps : List Bool) (Y Nn : Nat)
    (he : ZFAt q o k S G D ps Y Nn)
    (hD : forall j, 1 <= j -> j <= 4 -> Nat.beq D (G + j) = false) (hSD : Nat.beq S D = false)
    (hS : forall j, 1 <= j -> j <= 4 -> Nat.beq S (G + j) = false)
    (w : Nat) (x : Nat -> List Bool) (h0 : x S = onesL w)
    (h1 : x (G + 1) = []) (h2 : x (G + 2) = []) (h3 : x (G + 3) = []) (h4 : x (G + 4) = []) (hd : x D = []) :
    Exists fun N => Exists fun y => N <= zfB ps.length w /\
      IRuns xs q N o x (tB (allF (rdL xs k (binV (rA ps [])) w [])) Y Nn) y /\
      (allF (rdL xs k (binV (rA ps [])) w []) = true -> forall i, y i = x i) := by
  have l1 : 1 <= 1 := Nat.le_refl 1
  have l2 : 1 <= 2 := Nat.le_of_ble_eq_true rfl
  have l3 : 1 <= 3 := Nat.le_of_ble_eq_true rfl
  have l4 : 1 <= 4 := Nat.le_of_ble_eq_true rfl
  have u2 : 2 <= 4 := Nat.le_of_ble_eq_true rfl
  have u3 : 3 <= 4 := Nat.le_of_ble_eq_true rfl
  have u4 : 4 <= 4 := Nat.le_refl 4
  obtain ⟨y1, R1, p1, k1⟩ := pushes_run xs q (G + 3) ps o x he.pu
  rw [h3] at p1
  have f1 : forall R, Nat.beq R (G + 3) = false -> y1 R = x R := k1
  have G13 : Nat.beq (G + 1) (G + 3) = false := hcd' _ _ (Found.Pnp2121.gg G 3 1 (Nat.le_of_ble_eq_true rfl))
  obtain ⟨N2, y2, b2, R2, s2, a1, a2, v3, a4, d2, k2, L2⟩ := fldS_run xs q (o + ps.length) k S G D he.rd hD hSD hS w
    (rA ps []) [] y1 (by rw [f1 S (hS 3 l3 u3)]; exact h0) (by rw [f1 _ G13]; exact h1)
    (by rw [f1 _ (hcd' _ _ (Found.Pnp2121.gg G 3 2 (Nat.le_of_ble_eq_true rfl)))]; exact h2) p1
    (by rw [f1 _ (Found.Pnp2121.gg G 4 3 (Nat.le_of_ble_eq_true rfl))]; exact h4) (by rw [f1 D (hD 3 l3 u3)]; exact hd)
  obtain ⟨y3, R3, c3, k3⟩ := Found.Pnp861.clr_run xs q (o + ps.length + 25) (G + 3) (o + ps.length + 26) he.c3 (y2 (G + 3)) y2 rfl
  obtain ⟨N4, y4, b4, R4, z4, k4⟩ := zero_run xs q (o + ps.length + 26) D Y Nn he.zr (rdL xs k (binV (rA ps [])) w []) y3
    (by rw [k3 D (hD 3 l3 u3)]; exact d2)
  rw [tB_bsel] at R4
  have lp : (rA ps []).length = ps.length := by rw [len_rA']; rfl
  have bN2 : N2 <= 21 * w + 3 + 6 * ps.length :=
    Nat.le_trans (Nat.le_add_right N2 _) (Nat.le_trans b2 (Nat.add_le_add_left (Nat.mul_le_mul_left 6
      (Nat.le_trans (ones_le_len _) (Nat.le_of_eq lp))) _))
  have bN3 : (y2 (G + 3)).length + 1 <= ps.length + w + 1 := Nat.add_le_add_right (by rw [<- lp]; exact L2) 1
  have bN4 : N4 <= w + 1 := by rw [Found.Pnp1339.len_rdL] at b4; exact b4
  refine ⟨ps.length + (N2 + ((y2 (G + 3)).length + 1 + N4)), y4,
    Nat.add_le_add_left (Nat.add_le_add bN2 (Nat.add_le_add bN3 bN4)) _,
    iruns_seq xs q ps.length _ _ _ _ _ _ _ R1 (iruns_seq xs q N2 _ _ _ _ _ _ _ R2 (iruns_seq xs q _ N4 _ _ _ _ _ _ R3 R4)), ?_⟩
  intro hz
  have fr : forall i, Nat.beq i (G + 1) = false -> Nat.beq i (G + 2) = false -> Nat.beq i (G + 3) = false ->
      Nat.beq i (G + 4) = false -> Nat.beq i D = false -> y4 i = x i := by
    intro i c1 c2 c3' c4 cD
    rw [k4 i cD, k3 i c3']
    refine split i S (fun e => ?_) (fun dS => ?_)
    · rw [e, s2, h0]
    · rw [k2 i (in4 G i c1 c2 c3' c4) cD dS, f1 i c3']
  exact same5 (G + 1) (G + 2) (G + 3) (G + 4) D x y4 fr
    (by rw [k4 _ (hcd' _ _ (hD 1 l1 l4)), k3 _ G13, a1, h1])
    (by rw [k4 _ (hcd' _ _ (hD 2 l2 u2)), k3 _ (hcd' _ _ (Found.Pnp2121.gg G 3 2 (Nat.le_of_ble_eq_true rfl))), a2, h2])
    (by rw [k4 _ (hcd' _ _ (hD 3 l3 u3)), c3, h3])
    (by rw [k4 _ (hcd' _ _ (hD 4 l4 u4)), k3 _ (Found.Pnp2121.gg G 4 3 (Nat.le_of_ble_eq_true rfl)), a4, h4])
    (by rw [z4 hz, hd])

end Found.Pnp2149

#print axioms Found.Pnp2149.same5
#print axioms Found.Pnp2149.in4
#print axioms Found.Pnp2149.tB_bsel
#print axioms Found.Pnp2149.zf_run
