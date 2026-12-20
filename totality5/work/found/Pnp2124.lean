/-
  T330 piece 2124. found/Pnp2124 -- one value of the last-toucher predicate (route (a)-2, concrete checker
  H10 step (v), part (E6) F4): the test lckZ (Pnp2101) uses the predicate p m = Nat.ble (hiR m) (hiR (j + 1)
  + e). PAt reads the high chunk of the number in M into T (HiRAt, Pnp2122), compares the bound held in H
  with it keeping both (LtCpAt, Pnp2123, work registers G + 1, G + 4, G + 2), and clears T on each exit.
  p_run: the run ends at tB (Nat.ble (hiR m) (binV h)) PT PF with T and the work registers empty, M, H
  and the supplies kept and every other register kept.

  ble_not, PAt, p_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2122
import found.Pnp2123

namespace Found.Pnp2124

set_option autoImplicit false

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (rdL hcd')
open Found.Pnp1294 (rA)
open Found.Pnp861 (ClrAt clr_run)
open Found.Pnp2098 (ltB)
open Found.Pnp2121 (gg)
open Found.Pnp2122 (HiRAt hir_run hir_val)
open Found.Pnp2123 (tB LtCpAt lt_run)

theorem ble_not (a b : Nat) : Nat.ble a b = !(ltB b a) := by
  cases Found.Pnp2092.lt_or_ge' b a with
  | inl h =>
    rw [Found.Pnp1315.ble_ff a b h]
    show false = !(Nat.ble (b + 1) a)
    rw [Nat.ble_eq_true_of_le h]
    rfl
  | inr h =>
    rw [Nat.ble_eq_true_of_le h]
    show true = !(Nat.ble (b + 1) a)
    rw [Found.Pnp1315.ble_ff (b + 1) a (Nat.lt_succ_of_le h)]
    rfl

structure PAt (q : List IIns) (o k Ss Sw G M Jk T H PT PF : Nat) (ps : List Bool) : Prop where
  hr : HiRAt q o k Ss Sw G M Jk T (o + 64 + ps.length) ps
  lt : LtCpAt q (o + 64 + ps.length) H T (G + 1) (G + 4) (G + 2) (o + 64 + ps.length + 36) (o + 64 + ps.length + 37)
  cy : ClrAt q (o + 64 + ps.length + 36) T PF
  cn : ClrAt q (o + 64 + ps.length + 37) T PT

theorem p_run (xs : List (List Bool)) (q : List IIns) (o k Ss Sw G M Jk T H PT PF : Nat) (ps : List Bool)
    (he : PAt q o k Ss Sw G M Jk T H PT PF ps)
    (hM : forall j, 1 <= j -> j <= 4 -> Nat.beq M (G + j) = false)
    (hSs : forall j, 1 <= j -> j <= 4 -> Nat.beq Ss (G + j) = false)
    (hSw : forall j, 1 <= j -> j <= 4 -> Nat.beq Sw (G + j) = false)
    (hJk : forall j, 1 <= j -> j <= 4 -> Nat.beq Jk (G + j) = false)
    (hT : forall j, 1 <= j -> j <= 4 -> Nat.beq T (G + j) = false)
    (hH : forall j, 1 <= j -> j <= 4 -> Nat.beq H (G + j) = false)
    (hMSs : Nat.beq M Ss = false) (hMSw : Nat.beq M Sw = false) (hMJk : Nat.beq M Jk = false) (hMT : Nat.beq M T = false)
    (hSsSw : Nat.beq Ss Sw = false) (hSsJk : Nat.beq Ss Jk = false) (hSsT : Nat.beq Ss T = false)
    (hSwJk : Nat.beq Sw Jk = false) (hSwT : Nat.beq Sw T = false) (hJkT : Nat.beq Jk T = false)
    (hHM : Nat.beq H M = false) (hHSs : Nat.beq H Ss = false) (hHSw : Nat.beq H Sw = false) (hHJk : Nat.beq H Jk = false)
    (hHT : Nat.beq H T = false)
    (s wh : Nat) (m h : List Bool) (x : Nat -> List Bool)
    (hm : x M = m) (hs : x Ss = onesL s) (hw : x Sw = onesL wh) (hj : x Jk = []) (hh : x H = h)
    (h1 : x (G + 1) = []) (h2 : x (G + 2) = []) (h3 : x (G + 3) = []) (h4 : x (G + 4) = []) (ht : x T = []) :
    Exists fun N => Exists fun y => N <= 64 * (m.length + ps.length + s + wh + 1) + (9 * (h.length + wh) + 6) + (wh + 1) /\
      IRuns xs q N o x (tB (Nat.ble (binV (rdL xs k (binV (rA ps m) + s) wh [])) (binV h)) PT PF) y /\
      y T = [] /\ y M = m /\ y H = h /\ y Ss = onesL s /\ y Sw = onesL wh /\ y Jk = [] /\
      y (G + 1) = [] /\ y (G + 2) = [] /\ y (G + 3) = [] /\ y (G + 4) = [] /\
      (forall i, (forall j, 1 <= j -> j <= 4 -> Nat.beq i (G + j) = false) -> Nat.beq i T = false ->
        Nat.beq i Ss = false -> Nat.beq i Sw = false -> Nat.beq i Jk = false -> Nat.beq i M = false ->
        Nat.beq i H = false -> y i = x i) := by
  have l1 : 1 <= 1 := Nat.le_refl 1
  have l2 : 1 <= 2 := Nat.le_of_ble_eq_true rfl
  have l3 : 1 <= 3 := Nat.le_of_ble_eq_true rfl
  have l4 : 1 <= 4 := Nat.le_of_ble_eq_true rfl
  have u1 : 1 <= 4 := l4
  have u2 : 2 <= 4 := Nat.le_of_ble_eq_true rfl
  have u3 : 3 <= 4 := Nat.le_of_ble_eq_true rfl
  have u4 : 4 <= 4 := Nat.le_refl 4
  have g41 : Nat.beq (G + 4) (G + 1) = false := gg G 4 1 (Nat.le_of_ble_eq_true rfl)
  have g21 : Nat.beq (G + 2) (G + 1) = false := gg G 2 1 (Nat.le_of_ble_eq_true rfl)
  have g42 : Nat.beq (G + 4) (G + 2) = false := gg G 4 2 (Nat.le_of_ble_eq_true rfl)
  obtain ⟨N1, y1, b1, R1, d1, m1, s1, w1, j1, z1, z2, z3, z4, k1⟩ := hir_run xs q o k Ss Sw G M Jk T (o + 64 + ps.length) ps he.hr
    hM hSs hSw hJk hT hMSs hMSw hMJk hMT hSsSw hSsJk hSsT hSwJk hSwT hJkT s wh m [] x hm hs hw hj h1 h2 h3 h4 ht
  have y1H : y1 H = h := by rw [k1 H hH hHT hHSs hHSw hHJk hHM]; exact hh
  obtain ⟨N2, y2, b2, R2, a2, t2, e1, e4, e2, k2⟩ := lt_run xs q (o + 64 + ps.length) H T (G + 1) (G + 4) (G + 2)
    (o + 64 + ps.length + 36) (o + 64 + ps.length + 37) he.lt hHT (hH 1 l1 u1) (hH 4 l4 u4) (hH 2 l2 u2)
    (hT 1 l1 u1) (hT 4 l4 u4) (hT 2 l2 u2) (hcd' _ _ g41) (hcd' _ _ g21) g42 h _ y1 y1H d1 z1 z4 z2
  have len : (rdL xs k (binV (rA ps m) + s) wh []).length = wh := Found.Pnp1339.len_rdL _ _ _ _
  have fr : forall (y : Nat -> List Bool), (forall r, Nat.beq r T = false -> y r = y2 r) ->
      y M = m /\ y H = h /\ y Ss = onesL s /\ y Sw = onesL wh /\ y Jk = [] /\
      y (G + 1) = [] /\ y (G + 2) = [] /\ y (G + 3) = [] /\ y (G + 4) = [] /\
      (forall i, (forall j, 1 <= j -> j <= 4 -> Nat.beq i (G + j) = false) -> Nat.beq i T = false ->
        Nat.beq i Ss = false -> Nat.beq i Sw = false -> Nat.beq i Jk = false -> Nat.beq i M = false ->
        Nat.beq i H = false -> y i = x i) := by
    intro y ky
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ky M hMT, k2 M (hcd' _ _ hHM) hMT (hM 1 l1 u1) (hM 4 l4 u4) (hM 2 l2 u2)]; exact m1
    · rw [ky H hHT]; exact a2
    · rw [ky Ss hSsT, k2 Ss (hcd' _ _ hHSs) hSsT (hSs 1 l1 u1) (hSs 4 l4 u4) (hSs 2 l2 u2)]; exact s1
    · rw [ky Sw hSwT, k2 Sw (hcd' _ _ hHSw) hSwT (hSw 1 l1 u1) (hSw 4 l4 u4) (hSw 2 l2 u2)]; exact w1
    · rw [ky Jk hJkT, k2 Jk (hcd' _ _ hHJk) hJkT (hJk 1 l1 u1) (hJk 4 l4 u4) (hJk 2 l2 u2)]; exact j1
    · rw [ky (G + 1) (hcd' _ _ (hT 1 l1 u1))]; exact e1
    · rw [ky (G + 2) (hcd' _ _ (hT 2 l2 u2))]; exact e2
    · have g3T : Nat.beq (G + 3) T = false := hcd' _ _ (hT 3 l3 u3)
      rw [ky (G + 3) g3T, k2 (G + 3) (hcd' _ _ (hH 3 l3 u3)) g3T (gg G 3 1 (Nat.le_of_ble_eq_true rfl))
        (hcd' _ _ (gg G 4 3 (Nat.le_of_ble_eq_true rfl))) (gg G 3 2 (Nat.le_of_ble_eq_true rfl))]; exact z3
    · rw [ky (G + 4) (hcd' _ _ (hT 4 l4 u4))]; exact e4
    · intro i hG iT iSs iSw iJk iM iH
      rw [ky i iT, k2 i iH iT (hG 1 l1 u1) (hG 4 l4 u4) (hG 2 l2 u2), k1 i hG iT iSs iSw iJk iM]
  rw [ble_not]
  have bnd : forall N3, N3 <= wh + 1 -> N1 + (N2 + N3) <= 64 * (m.length + ps.length + s + wh + 1) + (9 * (h.length + wh) + 6) + (wh + 1) :=
    fun N3 h3 => by
      rw [<- Nat.add_assoc]
      exact Nat.add_le_add (Nat.add_le_add b1 (by rw [len] at b2; exact b2)) h3
  cases c : ltB (binV h) (binV (rdL xs k (binV (rA ps m) + s) wh [])) with
  | true =>
    rw [c] at R2
    obtain ⟨y3, R3, e3, k3⟩ := clr_run xs q (o + 64 + ps.length + 36) T PF he.cy _ y2 t2
    rw [len] at R3
    exact ⟨N1 + (N2 + (wh + 1)), y3, bnd _ (Nat.le_refl _),
      iruns_seq xs q N1 _ _ _ _ _ _ _ R1 (iruns_seq xs q N2 _ _ _ _ _ _ _ R2 R3), e3, fr y3 k3⟩
  | false =>
    rw [c] at R2
    obtain ⟨y3, R3, e3, k3⟩ := clr_run xs q (o + 64 + ps.length + 37) T PT he.cn _ y2 t2
    rw [len] at R3
    exact ⟨N1 + (N2 + (wh + 1)), y3, bnd _ (Nat.le_refl _),
      iruns_seq xs q N1 _ _ _ _ _ _ _ R1 (iruns_seq xs q N2 _ _ _ _ _ _ _ R2 R3), e3, fr y3 k3⟩

end Found.Pnp2124

#print axioms Found.Pnp2124.ble_not
#print axioms Found.Pnp2124.p_run
