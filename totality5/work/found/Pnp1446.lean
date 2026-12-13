/-
  T330 piece 1446. found/Pnp1446 -- the J list is strictly increasing (route (a)-2, PNP_MAP note 91
  progress 95, (J1)): the list of J blocks in y is a run of fixed-width fields (width W) at position
  value P, n of them. The check uses its own area of registers from R2 with the layout of the work
  area (field group R2 + 13 .. R2 + 17 with position R2 + 16, current entry R2 + 23, scratch
  R2 + 19 .. R2 + 21), so the order check OrdAt of Pnp1443 is reused with R := R2.
  SortAt: at the head pop the count Jn (empty: leave to Ex), empty R2 + 23, read the next field onto
  it, run the order check (previous entry Pv, first flag F), jump back. sort_run: from a field group
  at P with Jn = onesL n and F empty or one bit, the run leaves to Nn or reaches Ex, and then the n
  entries are strictly increasing, the field group stands after the last entry (and the first is above Pv when F starts empty); registers outside
  R2 .. R2 + 91 other than Jn, F, Pv are kept.

  jE, SortAt, sort_run.
    * SortAt; sort_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1443

namespace Found.Pnp1446

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons irun1_jmp)
open Found.Pnp779 (onesL)
open Found.Pnp861 (ClrAt clr_run)
open Found.Pnp1289 (rdL hcd')
open Found.Pnp1305 (nb_lt nb_gt)
open Found.Pnp1325 (nb)
open Found.Pnp1336 (FldsAt flds_run)
open Found.Pnp1443 (OrdAt ord_run)

/-- Entry i of the list at P. -/
def jE (xs : List (List Bool)) (k P W i : Nat) : List Bool := rdL xs k (P + i * W) W []

structure SortAt (q : List IIns) (h k R2 Jn F Pv Ex a1 a2 d1 d2 dc d3 d4 Nn ed : Nat) : Prop where
  hd : inthI q h = some (.base (.pop Jn Ex a1 a1))
  cl : ClrAt q a1 (R2 + 23) a2
  fl : FldsAt q a2 k (R2 + 13) (fun _ => R2 + 23) 1
  od : OrdAt q (a2 + 25 * 1) R2 F Pv d1 d2 dc d3 d4 Nn ed
  bk : inthI q ed = some (.base (.jmp h))

theorem e_step (P W i : Nat) : P + W + i * W = P + (i + 1) * W := by lib_nat

theorem e_pos (P W n : Nat) : P + 1 * W + n * W = P + (n + 1) * W := by lib_nat

theorem sort_run (xs : List (List Bool)) (q : List IIns) (h k R2 Jn F Pv Ex a1 a2 d1 d2 dc d3 d4 Nn ed : Nat)
    (he : SortAt q h k R2 Jn F Pv Ex a1 a2 d1 d2 dc d3 d4 Nn ed)
    (hJ : Jn < R2 \/ R2 + 92 <= Jn) (hF : F < R2 \/ R2 + 92 <= F) (hP : Pv < R2 \/ R2 + 92 <= Pv)
    (hPF : Nat.beq Pv F = false) (hJF : Nat.beq Jn F = false) (hJP : Nat.beq Jn Pv = false) (W : Nat) :
    forall (n P : Nat) (x : Nat -> List Bool), x Jn = onesL n ->
    x (R2 + 13) = onesL W -> x (R2 + 14) = [] -> x (R2 + 15) = [] -> binV (x (R2 + 16)) = P -> x (R2 + 17) = [] ->
    x (R2 + 19) = [] -> x (R2 + 20) = [] -> x (R2 + 21) = [] -> (x F = [] \/ x F = true :: []) ->
    Exists fun N => Exists fun y =>
      (IRuns xs q N h x Ex y /\ binV (y (R2 + 16)) = P + n * W /\ (0 < n -> x F = [] -> binV (x Pv) < binV (jE xs k P W 0)) /\
        (forall i, i + 1 < n -> binV (jE xs k P W i) < binV (jE xs k P W (i + 1))) /\
        forall i, (i < R2 \/ R2 + 92 <= i) -> Nat.beq i Jn = false -> Nat.beq i F = false -> Nat.beq i Pv = false ->
          y i = x i) \/
      IRuns xs q N h x Nn y
  | 0, P, x, xJ, _, _, _, gp, _, _, _, _, _ =>
    ⟨1, x, Or.inl ⟨irun1_pop_nil xs q h Jn Ex a1 a1 he.hd x xJ, by rw [Nat.zero_mul, Nat.add_zero]; exact gp, fun hn => absurd hn (Nat.lt_irrefl 0),
      fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ _ _ => rfl⟩⟩
  | n + 1, P, x, xJ, g0, g1, g2, gp, g4, z19, z20, z21, xF => by
    have oR : forall z, (z < R2 \/ R2 + 92 <= z) -> forall c, c < 92 -> Nat.beq (R2 + c) z = false := fun z hz c hc => by
      cases hz with
      | inl v => exact nb_gt _ _ (Nat.lt_of_lt_of_le v (Nat.le_add_right R2 c))
      | inr v => exact nb_lt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc R2) v)
    have oR2 : forall z, (z < R2 \/ R2 + 92 <= z) -> forall c, c < 92 -> Nat.beq z (R2 + c) = false := fun z hz c hc =>
      hcd' _ _ (oR z hz c hc)
    have L : forall c, Nat.ble (c + 1) 92 = true -> c < 92 := fun c h => Nat.le_of_ble_eq_true h
    have R0 := irun1_pop_cons xs q h Jn Ex a1 a1 he.hd x true (onesL n) xJ
    let x0 := upd x Jn (onesL n)
    have k0 : forall i, Nat.beq i Jn = false -> x0 i = x i := fun i hi => upd_other x Jn i (onesL n) hi
    obtain ⟨y1, R1, c23, k1⟩ := clr_run xs q a1 (R2 + 23) a2 he.cl (x0 (R2 + 23)) x0 rfl
    have K1 : forall c, c < 92 -> Nat.beq c 23 = false -> y1 (R2 + c) = x (R2 + c) := fun c hc h =>
      (k1 _ (nb R2 c 23 h)).trans (k0 _ (oR Jn hJ c hc))
    have p0 : binV (y1 (R2 + 13 + 3)) = P := by
      show binV (y1 (R2 + 16)) = P
      rw [K1 16 (L 16 rfl) rfl]; exact gp
    obtain ⟨N2, y2, _, R2', f0, f1, f2, f3, f4, fd, fk⟩ := flds_run xs q a2 k (R2 + 13) (fun _ => R2 + 23) W 1 he.fl
      (fun i j _ hj => by
        show Nat.beq (R2 + 23) (R2 + 13 + j) = false
        rw [Nat.add_assoc]
        exact nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 13) (Nat.le_of_ble_eq_true rfl : 17 < 23)) R2))
      (fun i j hij hj => absurd (Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ hj)) (Nat.not_lt_zero i))
      (y1 (R2 + 13 + 3)) y1 ((K1 13 (L 13 rfl) rfl).trans g0) ((K1 14 (L 14 rfl) rfl).trans g1)
      ((K1 15 (L 15 rfl) rfl).trans g2) rfl ((K1 17 (L 17 rfl) rfl).trans g4)
    have gR : forall c, c < 13 \/ (17 < c /\ c < 92) -> forall j, j <= 4 -> Nat.beq (R2 + c) (R2 + 13 + j) = false :=
      fun c hc j hj => by
        rw [Nat.add_assoc]
        cases hc with
        | inl v => exact nb_lt _ _ (Nat.add_lt_add_left (Nat.lt_of_lt_of_le v (Nat.le_add_right 13 j)) R2)
        | inr v => exact nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 13) v.1) R2)
    have K2 : forall c, (17 < c /\ c < 92) -> Nat.beq c 23 = false -> y2 (R2 + c) = x (R2 + c) := fun c hc h =>
      (fk _ (gR c (Or.inr hc)) (fun _ _ => nb R2 c 23 h)).trans (K1 c hc.2 h)
    have e23 : y2 (R2 + 23) = jE xs k P W 0 := by
      have t := fd 0 (Nat.le_refl 1)
      rw [p0, c23] at t
      exact t
    have K2o : forall i, (i < R2 \/ R2 + 92 <= i) -> Nat.beq i Jn = false -> y2 i = x i := fun i hi hj => by
      rw [fk i (fun j hj' => by rw [Nat.add_assoc]; exact oR2 i hi (13 + j) (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj' 13) (Nat.le_of_ble_eq_true rfl)))
        (fun _ _ => oR2 i hi 23 (L 23 rfl)), k1 i (oR2 i hi 23 (L 23 rfl)), k0 i hj]
    have l1 : forall c, Nat.ble 18 c = true -> Nat.ble (c + 1) 92 = true -> 17 < c /\ c < 92 := fun c a b =>
      ⟨Nat.le_of_ble_eq_true a, Nat.le_of_ble_eq_true b⟩
    obtain ⟨N3, y3, r3⟩ := ord_run xs q (a2 + 25 * 1) R2 F Pv d1 d2 dc d3 d4 Nn ed he.od hF hP hPF (jE xs k P W 0) y2 e23
      ((K2 19 (l1 19 rfl rfl) rfl).trans z19) ((K2 20 (l1 20 rfl rfl) rfl).trans z20) ((K2 21 (l1 21 rfl rfl) rfl).trans z21)
      (by rw [K2o F hF (hcd' _ _ hJF)]; exact xF)
    have R012 := iruns_seq xs q 1 _ _ _ _ _ _ _ R0 (iruns_seq xs q _ N2 _ _ _ _ _ _ R1 R2')
    cases r3 with
    | inr Fl => exact ⟨_, y3, Or.inr (iruns_seq xs q _ N3 _ _ _ _ _ _ R012 Fl)⟩
    | inl OK =>
      obtain ⟨R3, oc, yP, yF, k3⟩ := OK
      have R4 := irun1_jmp xs q ed h he.bk y3
      have W3 : forall c, c < 92 -> y3 (R2 + c) = y2 (R2 + c) := fun c hc => k3 _ (oR Pv hP c hc) (oR F hF c hc)
      have yJ : y3 Jn = onesL n := by
        rw [k3 Jn hJP hJF, fk Jn (fun j hj' => by rw [Nat.add_assoc]; exact oR2 Jn hJ (13 + j) (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj' 13) (Nat.le_of_ble_eq_true rfl)))
          (fun _ _ => oR2 Jn hJ 23 (L 23 rfl)), k1 Jn (oR2 Jn hJ 23 (L 23 rfl))]
        exact upd_same x Jn (onesL n)
      have p3 : binV (y3 (R2 + 16)) = P + 1 * W := by
        rw [W3 16 (L 16 rfl)]; show binV (y2 (R2 + 13 + 3)) = P + 1 * W; rw [f3, p0]
      obtain ⟨N5, y5, r5⟩ := sort_run xs q h k R2 Jn F Pv Ex a1 a2 d1 d2 dc d3 d4 Nn ed he hJ hF hP hPF hJF hJP W
        n (P + 1 * W) y3 yJ ((W3 13 (L 13 rfl)).trans f0) ((W3 14 (L 14 rfl)).trans f1) ((W3 15 (L 15 rfl)).trans f2)
        p3 ((W3 17 (L 17 rfl)).trans f4)
        ((W3 19 (L 19 rfl)).trans ((K2 19 (l1 19 rfl rfl) rfl).trans z19))
        ((W3 20 (L 20 rfl)).trans ((K2 20 (l1 20 rfl rfl) rfl).trans z20))
        ((W3 21 (L 21 rfl)).trans ((K2 21 (l1 21 rfl rfl) rfl).trans z21)) (Or.inl yF)
      have R0123 := iruns_seq xs q _ 1 _ _ _ _ _ _ (iruns_seq xs q _ N3 _ _ _ _ _ _ R012 R3) R4
      have eW : P + 1 * W = P + W := by rw [Nat.one_mul]
      cases r5 with
      | inr Fl => exact ⟨_, y5, Or.inr (iruns_seq xs q _ N5 _ _ _ _ _ _ R0123 Fl)⟩
      | inl OK5 =>
        obtain ⟨R5, pos5, first5, ord5, k5⟩ := OK5
        refine ⟨_, y5, Or.inl ⟨iruns_seq xs q _ N5 _ _ _ _ _ _ R0123 R5, by rw [pos5]; exact e_pos P W n, fun _ hx => ?_, fun i hi => ?_,
          fun i a b c d => ?_⟩⟩
        · have t := oc (by rw [K2o F hF (hcd' _ _ hJF)]; exact hx)
          rw [K2o Pv hP (hcd' _ _ hJP)] at t
          exact t
        · cases i with
          | zero =>
            have t := first5 (Nat.lt_of_succ_lt_succ hi) yF
            rw [yP] at t
            show binV (rdL xs k (P + 0 * W) W []) < binV (rdL xs k (P + (0 + 1) * W) W [])
            rw [<- e_step, Nat.zero_mul, Nat.add_zero, Nat.add_zero]
            have e2 : jE xs k (P + 1 * W) W 0 = rdL xs k (P + W) W [] := by
              show rdL xs k (P + 1 * W + 0 * W) W [] = rdL xs k (P + W) W []
              rw [Nat.zero_mul, Nat.add_zero, eW]
            have e0 : jE xs k P W 0 = rdL xs k P W [] := by
              show rdL xs k (P + 0 * W) W [] = _; rw [Nat.zero_mul, Nat.add_zero]
            rw [e2, e0] at t
            exact t
          | succ i =>
            have t := ord5 i (Nat.lt_of_succ_lt_succ hi)
            show binV (rdL xs k (P + (i + 1) * W) W []) < binV (rdL xs k (P + (i + 1 + 1) * W) W [])
            rw [<- e_step, <- e_step]
            have e1 : jE xs k (P + 1 * W) W i = rdL xs k (P + W + i * W) W [] := by
              show rdL xs k (P + 1 * W + i * W) W [] = _; rw [eW]
            have e2 : jE xs k (P + 1 * W) W (i + 1) = rdL xs k (P + W + (i + 1) * W) W [] := by
              show rdL xs k (P + 1 * W + (i + 1) * W) W [] = _; rw [eW]
            rw [e1, e2] at t
            exact t
        · rw [k5 i a b c d, k3 i d c, K2o i a b]

end Found.Pnp1446

#print axioms Found.Pnp1446.e_step
#print axioms Found.Pnp1446.e_pos
#print axioms Found.Pnp1446.sort_run
