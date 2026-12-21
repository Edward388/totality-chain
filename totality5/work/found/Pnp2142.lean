/-
  T330 piece 2142. found/Pnp2142 -- the inner search loop (route (a)-2, concrete checker H10 step (v), part
  (E6) F5 (d)). The cone test asks, for a number x of the test name, whether some later number v satisfies
  a test h. AnyAt copies the position register pp and the counter C into the scratch block H + 1, H + 2
  (with H + 4 as the empty helper), runs the length-bounded scan loop (Pnp2141) over the copies with a body
  that decides the negation of h on the number read into H + 3, and at either exit clears H + 3, H + 2,
  H + 1. any_run: the run ends at Yes exactly when anyB h holds of the M numbers read from z, at No
  otherwise, and every register is as it was, within anyBd steps. any_not: anyB h l is the negation of
  allL of the negation of h.

  any_not, anyBd, AnyAt, any_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2141
import found.Pnp2134

namespace Found.Pnp2142

set_option autoImplicit false

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (hcd')
open Found.Pnp1294 (CopyAt copy_run app_nil2)
open Found.Pnp2107 (anyB)
open Found.Pnp2114 (Pos)
open Found.Pnp2115 (decNs2)
open Found.Pnp2121 (gg)
open Found.Pnp2123 (tB)
open Found.Pnp2125 (split)
open Found.Pnp2132 (ScanAt Off4 allN allL allN_eq)
open Found.Pnp2134 (Clr3At clear3 gfree)
open Found.Pnp2141 (allT_const scanTL_run)

theorem any_not (h : Nat -> Bool) : forall l : List Nat, anyB h l = !(allL (fun w => !(h w)) l)
  | [] => rfl
  | v :: l => by
    show (h v || anyB h l) = !(!(h v) && allL (fun w => !(h w)) l)
    rw [any_not h l]
    cases h v <;> rfl

def anyBd (B M Kb : Nat) : Nat :=
  7 * B + 2 + (7 * M + 2 + ((M * (1 + (B + 1) * (12 * B + 30) + Kb + (B + 1)) + 1) + ((B + 1) + ((M + 1) + (B + 1)))))

structure AnyAt (q : List IIns) (o k2 pp C H a1 a2 oB oC E Out e1 e2 f1 f2 Yes No : Nat) : Prop where
  c1 : CopyAt q o pp (H + 1) (H + 4) a1
  c2 : CopyAt q a1 C (H + 2) (H + 4) a2
  sc : ScanAt q a2 k2 (H + 2) (H + 1) (H + 3) (H + 4) oB oC E
  ce : Clr3At q E (H + 3) (H + 2) (H + 1) e1 e2 No
  co : Clr3At q Out (H + 3) (H + 2) (H + 1) f1 f2 Yes

theorem any_run (xs : List (List Bool)) (q : List IIns) (o k2 pp C H a1 a2 oB oC E Out e1 e2 f1 f2 Yes No : Nat)
    (he : AnyAt q o k2 pp C H a1 a2 oB oC E Out e1 e2 f1 f2 Yes No)
    (hp : forall j, 1 <= j -> j <= 4 -> Nat.beq pp (H + j) = false)
    (hc : forall j, 1 <= j -> j <= 4 -> Nat.beq C (H + j) = false) (hpC : Nat.beq pp C = false)
    (h : Nat -> Bool) (Kb B M : Nat) (z lp : List Bool) (x : Nat -> List Bool)
    (hb : forall y : Nat -> List Bool, (forall i, Nat.beq i (H + 1) = false -> Nat.beq i (H + 2) = false ->
        Nat.beq i (H + 3) = false -> Nat.beq i (H + 4) = false -> y i = x i) -> y (H + 4) = [] -> (y (H + 3)).length <= B ->
      Exists fun N => Exists fun y' => N <= Kb /\ IRuns xs q N oB y (tB (!(h (binV (y (H + 3))))) oC Out) y' /\
        forall i, y' i = y i)
    (hpp : x pp = lp) (hP : Pos xs k2 (binV lp) z) (hB : lp.length + z.length <= B) (hC : x C = onesL M)
    (x1 : x (H + 1) = []) (x2 : x (H + 2) = []) (x3 : x (H + 3) = []) (x4 : x (H + 4) = []) :
    Exists fun N => Exists fun y => N <= anyBd B M Kb /\
      IRuns xs q N o x (tB (anyB h (decNs2 M z).1) Yes No) y /\ forall i, y i = x i := by
  have l1 : 1 <= 1 := Nat.le_refl 1
  have l2 : 1 <= 2 := Nat.le_of_ble_eq_true rfl
  have l3 : 1 <= 3 := Nat.le_of_ble_eq_true rfl
  have l4 : 1 <= 4 := Nat.le_of_ble_eq_true rfl
  have u2 : 2 <= 4 := Nat.le_of_ble_eq_true rfl
  have u3 : 3 <= 4 := Nat.le_of_ble_eq_true rfl
  have u4 : 4 <= 4 := Nat.le_refl 4
  have g21 : Nat.beq (H + 2) (H + 1) = false := gg H 2 1 (Nat.le_of_ble_eq_true rfl)
  have g31 : Nat.beq (H + 3) (H + 1) = false := gg H 3 1 (Nat.le_of_ble_eq_true rfl)
  have g41 : Nat.beq (H + 4) (H + 1) = false := gg H 4 1 (Nat.le_of_ble_eq_true rfl)
  have g32 : Nat.beq (H + 3) (H + 2) = false := gg H 3 2 (Nat.le_of_ble_eq_true rfl)
  have g42 : Nat.beq (H + 4) (H + 2) = false := gg H 4 2 (Nat.le_of_ble_eq_true rfl)
  have g43 : Nat.beq (H + 4) (H + 3) = false := gg H 4 3 (Nat.le_of_ble_eq_true rfl)
  obtain ⟨N1, y1, b1, R1, a1p, c1, t1, k1⟩ := copy_run xs q o pp (H + 1) (H + 4) a1 he.c1 (hp 4 l4 u4) (hcd' _ _ g41) (hp 1 l1 l4)
    (hcd' _ _ (hp 1 l1 l4)) (hcd' _ _ (hp 4 l4 u4)) lp [] x hpp x1 x4
  rw [app_nil2] at c1
  obtain ⟨N2, y2, b2, R2, a2C, c2, t2, kk2⟩ := copy_run xs q a1 C (H + 2) (H + 4) a2 he.c2 (hc 4 l4 u4) (hcd' _ _ g42) (hc 2 l2 u2)
    (hcd' _ _ (hc 2 l2 u2)) (hcd' _ _ (hc 4 l4 u4)) (onesL M) [] y1
    (by rw [k1 C (hcd' _ _ hpC) (hc 1 l1 l4) (hc 4 l4 u4)]; exact hC)
    (by rw [k1 (H + 2) (hcd' _ _ (hp 2 l2 u2)) g21 (hcd' _ _ g42)]; exact x2) t1
  rw [app_nil2] at c2
  have a2' : forall i, Nat.beq i (H + 1) = false -> Nat.beq i (H + 2) = false -> Nat.beq i (H + 3) = false ->
      Nat.beq i (H + 4) = false -> y2 i = x i := fun i b1' b2' _ b4' =>
    split i C (fun e => by rw [e, a2C, hC]) fun fC =>
    split i pp (fun e => by rw [e, kk2 pp hpC (hp 2 l2 u2) (hp 4 l4 u4), a1p, hpp]) fun fp => by
      rw [kk2 i fC b2' b4', k1 i fp b1' b4']
  have y21 : y2 (H + 1) = lp := by rw [kk2 (H + 1) (hcd' _ _ (hc 1 l1 l4)) (hcd' _ _ g21) (hcd' _ _ g41)]; exact c1
  have y23 : y2 (H + 3) = [] := by
    rw [kk2 (H + 3) (hcd' _ _ (hc 3 l3 u3)) g32 (hcd' _ _ g43), k1 (H + 3) (hcd' _ _ (hp 3 l3 u3)) g31 (hcd' _ _ g43)]; exact x3
  have hI : forall u v : Nat -> List Bool, (forall i, Nat.beq i (H + 1) = false -> Nat.beq i (H + 2) = false ->
      Nat.beq i (H + 3) = false -> Nat.beq i (H + 4) = false -> u i = x i) -> Off4 (H + 1) (H + 2) (H + 3) (H + 4) u v ->
      (forall i, Nat.beq i (H + 1) = false -> Nat.beq i (H + 2) = false ->
      Nat.beq i (H + 3) = false -> Nat.beq i (H + 4) = false -> v i = x i) :=
    fun u v hu hv i c1' c2' c3' c4' => (hv i c1' c2' c3' c4').trans (hu i c1' c2' c3' c4')
  obtain ⟨N3, y3, R3, f3, t3, lp3, lX3, lC3, b3⟩ := scanTL_run (xs := xs) (q := q) (o := a2) (k2 := k2) (C := H + 2) (pp := H + 1)
    (X := H + 3) (t := H + 4) (oB := oB) (oC := oC) (E := E) (Out := Out) he.sc (hcd' _ _ g41) g31 (hcd' _ _ g43) (hcd' _ _ g31) g43
    g21 (hcd' _ _ g32) (hcd' _ _ g42) (hcd' _ _ g21) g42
    (fun u => forall i, Nat.beq i (H + 1) = false -> Nat.beq i (H + 2) = false ->
      Nat.beq i (H + 3) = false -> Nat.beq i (H + 4) = false -> u i = x i)
    (fun w _ _ => !(h w)) Kb B M hI (fun u _ _ _ hu ht _ _ _ _ hX _ => hb u hu ht hX) M z y2 lp (Nat.le_refl M) c2 y21 hP hB y23 t2 a2'
  rw [allT_const (fun w => !(h w)) M z, allN_eq] at R3
  have i3 := hI y2 y3 a2' f3
  have hlp : lp.length <= B := Nat.le_trans (Nat.le_add_right _ _) hB
  have fin : forall (c : Bool) (Ex F ee1 ee2 : Nat), Clr3At q Ex (H + 3) (H + 2) (H + 1) ee1 ee2 F ->
      IRuns xs q N3 a2 y2 Ex y3 -> tB (anyB h (decNs2 M z).1) Yes No = F ->
      Exists fun N => Exists fun y => N <= anyBd B M Kb /\
        IRuns xs q N o x (tB (anyB h (decNs2 M z).1) Yes No) y /\ forall i, y i = x i := by
    intro _ Ex F ee1 ee2 cl R3' eF
    obtain ⟨y4, R4, w3, w2, w1, k4⟩ := clear3 xs q Ex (H + 3) (H + 2) (H + 1) ee1 ee2 F cl g32 g31 g21 y3
    rw [eF]
    refine ⟨N1 + (N2 + (N3 + ((y3 (H + 3)).length + 1 + ((y3 (H + 2)).length + 1 + ((y3 (H + 1)).length + 1))))), y4, ?_,
      iruns_seq xs q N1 _ _ _ _ _ _ _ R1 (iruns_seq xs q N2 _ _ _ _ _ _ _ R2 (iruns_seq xs q N3 _ _ _ _ _ _ _ R3' R4)), ?_⟩
    · refine Nat.add_le_add (Nat.le_trans b1 (Nat.add_le_add_right (Nat.mul_le_mul_left 7 hlp) 2))
        (Nat.add_le_add (by rw [Found.Pnp1326.len_ones1] at b2; exact b2) (Nat.add_le_add b3 ?_))
      exact Nat.add_le_add (Nat.add_le_add_right lX3 1) (Nat.add_le_add (Nat.add_le_add_right lC3 1) (Nat.add_le_add_right lp3 1))
    · intro i
      exact split i (H + 3) (fun e => by rw [e, w3, x3]) fun c3' =>
        split i (H + 2) (fun e => by rw [e, w2, x2]) fun c2' =>
        split i (H + 1) (fun e => by rw [e, w1, x1]) fun c1' =>
        split i (H + 4) (fun e => by rw [e, k4 _ g43 g42 g41, t3, x4]) fun c4' => by
          rw [k4 i c3' c2' c1']; exact i3 i c1' c2' c3' c4'
  have an := any_not h (decNs2 M z).1
  cases hv : allL (fun w => !(h w)) (decNs2 M z).1 with
  | true =>
    rw [hv] at R3 an
    exact fin true E No e1 e2 he.ce R3 (by rw [an]; rfl)
  | false =>
    rw [hv] at R3 an
    exact fin false Out Yes f1 f2 he.co R3 (by rw [an]; rfl)

end Found.Pnp2142

#print axioms Found.Pnp2142.any_not
#print axioms Found.Pnp2142.any_run
