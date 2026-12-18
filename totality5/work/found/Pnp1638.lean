/-
  T330 piece 1638. found/Pnp1638 -- the order check as a decision (route (a)-2, PNP_MAP note 91
  progress 280, completeness step D5): ord_runD is ord_run (Pnp1443) whose reject branch also says why:
  the item is not the first one and its node number is not above the previous one.

  ord_runD.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1443
import found.Pnp1442
import found.Pnp1440

namespace Found.Pnp1638

set_option autoImplicit false

open Found.Pnp1443 (rd_tr)

open Found.Pnp1443 (OrdAt)

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons)
open Found.Pnp779 (onesL)
open Found.Pnp861 (ClrAt clr_run)
open Found.Pnp1294 (CopyAt)
open Found.Pnp1305 (nb_lt nb_gt)
open Found.Pnp1314 (tgt)
open Found.Pnp1315 (cmpN_lt cmpN_gt cmpN_eq cmpL_val tri)
open Found.Pnp1325 (nb)
open Found.Pnp1430 (Ready)
open Found.Pnp1440 (cp1)
open Found.Pnp1442 (CmpGAt cmp_runG)



theorem ord_runD (xs : List (List Bool)) (q : List IIns) (o R F Pv a1 a2 oc a3 a4 Nn e : Nat)
    (he : OrdAt q o R F Pv a1 a2 oc a3 a4 Nn e)
    (hF : F < R \/ R + 92 <= F) (hP : Pv < R \/ R + 92 <= Pv) (hPF : Nat.beq Pv F = false)
    (jv : List Bool) (x : Nat -> List Bool) (x23 : x (R + 23) = jv) (x19 : x (R + 19) = [])
    (x20 : x (R + 20) = []) (x21 : x (R + 21) = []) (xF : x F = [] \/ x F = true :: []) :
    Exists fun N => Exists fun y =>
      (IRuns xs q N o x e y /\ (x F = [] -> binV (x Pv) < binV jv) /\ y Pv = jv /\ y F = [] /\
        forall i, Nat.beq i Pv = false -> Nat.beq i F = false -> y i = x i) \/
      (IRuns xs q N o x Nn y /\ x F = [] /\ binV jv <= binV (x Pv)) := by
  have oR : forall z, (z < R \/ R + 92 <= z) -> forall c, c < 92 -> Nat.beq z (R + c) = false /\ Nat.beq (R + c) z = false :=
    fun z hz c hc => by
      cases hz with
      | inl v => exact ⟨nb_lt _ _ (Nat.lt_of_lt_of_le v (Nat.le_add_right R c)), nb_gt _ _ (Nat.lt_of_lt_of_le v (Nat.le_add_right R c))⟩
      | inr v => exact ⟨nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc R) v), nb_lt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc R) v)⟩
  have L : forall c, Nat.ble (c + 1) 92 = true -> c < 92 := fun c h => Nat.le_of_ble_eq_true h
  have P21 := oR Pv hP 21 (L 21 rfl)
  have P23 := oR Pv hP 23 (L 23 rfl)
  -- the end part: empty Pv, copy R + 23 onto it
  have fin : forall (z : Nat -> List Bool), z (R + 23) = jv -> z (R + 21) = [] ->
      Exists fun N => Exists fun y => IRuns xs q N a3 z e y /\ y Pv = jv /\
        forall i, Nat.beq i Pv = false -> y i = z i := fun z z23 z21 => by
    obtain ⟨y1, R1, p1, k1⟩ := clr_run xs q a3 Pv a4 he.cl (z Pv) z rfl
    obtain ⟨N2, y2, R2, b2, k2⟩ := cp1 xs q a4 (R + 23) Pv (R + 21) e he.cp (nb R 23 21 rfl) P21.1 P23.2 jv y1
      ((k1 _ P23.2).trans z23) p1 ((k1 _ P21.2).trans z21)
    exact ⟨_, y2, iruns_seq xs q _ N2 _ _ _ _ _ _ R1 R2, b2, fun i hi => (k2 i hi).trans (k1 i hi)⟩
  cases xF with
  | inr h1 =>
    have R0 := irun1_pop_cons xs q o F a1 a3 a3 he.pf x true [] h1
    have k0 : forall i, Nat.beq i F = false -> upd x F [] i = x i := fun i hi => upd_other x F i [] hi
    obtain ⟨N1, y1, R1, p1, k1⟩ := fin (upd x F []) ((k0 _ (oR F hF 23 (L 23 rfl)).2).trans x23)
      ((k0 _ (oR F hF 21 (L 21 rfl)).2).trans x21)
    refine ⟨_, y1, Or.inl ⟨iruns_seq xs q 1 N1 _ _ _ _ _ _ R0 R1, (fun h => nomatch (h1.symm.trans h)),
      p1, ?_, fun i a b => (k1 i a).trans (k0 i b)⟩⟩
    rw [k1 F (Found.Pnp1289.hcd' _ _ hPF)]; exact upd_same x F []
  | inl h0 =>
    have R0 := irun1_pop_nil xs q o F a1 a3 a3 he.pf x h0
    obtain ⟨N1, y1, R1, b1, k1⟩ := cp1 xs q a1 (R + 23) (R + 19) (R + 21) a2 he.c0 (nb R 23 21 rfl) (nb R 19 21 rfl)
      (nb R 23 19 rfl) jv x x23 x19 x21
    obtain ⟨N2, y2, R2, b2, k2⟩ := cp1 xs q a2 Pv (R + 20) (R + 21) (oc + 4) he.c1 P21.1 (nb R 20 21 rfl)
      (oR Pv hP 20 (L 20 rfl)).1 (x Pv) y1 ((k1 Pv (oR Pv hP 19 (L 19 rfl)).1)) ((k1 _ (nb R 20 19 rfl)).trans x20)
      ((k1 _ (nb R 21 19 rfl)).trans x21)
    have a19 : y2 (R + 19) = jv := (k2 _ (nb R 19 20 rfl)).trans b1
    obtain ⟨N3, y3, _, R3, z19, z20, k3⟩ := cmp_runG xs q oc Nn Nn a3 (R + 19) (R + 20) (nb R 19 20 rfl) (nb R 20 19 rfl)
      he.cm jv (x Pv) y2 a19 b2
    rw [cmpL_val] at R3
    have W3 : forall i, Nat.beq i Pv = false -> y3 i = x i := fun i hi => by
      cases h19 : Nat.beq i (R + 19) with
      | true => rw [Found.Pnp115.beq_eq _ _ h19, z19]; exact x19.symm
      | false =>
        cases h20 : Nat.beq i (R + 20) with
        | true => rw [Found.Pnp115.beq_eq _ _ h20, z20]; exact x20.symm
        | false => rw [k3 i h19 h20, k2 i h20, k1 i h19]
    have R012 := iruns_seq xs q 1 _ _ _ _ _ _ _ R0 (iruns_seq xs q N1 _ _ _ _ _ _ _ R1 R2)
    cases tri (binV jv) (binV (x Pv)) with
    | inl lt =>
      rw [cmpN_lt _ _ _ lt] at R3
      exact ⟨_, y3, Or.inr ⟨iruns_seq xs q _ N3 _ _ _ _ _ _ R012 R3, h0, Nat.le_of_lt lt⟩⟩
    | inr h =>
      cases h with
      | inl eq =>
        rw [eq, cmpN_eq] at R3
        exact ⟨_, y3, Or.inr ⟨iruns_seq xs q _ N3 _ _ _ _ _ _ R012 R3, h0, Nat.le_of_eq eq⟩⟩
      | inr gt =>
        rw [cmpN_gt _ _ _ gt] at R3
        obtain ⟨N4, y4, R4, p4, k4⟩ := fin y3 ((W3 _ P23.2).trans x23) ((W3 _ P21.2).trans x21)
        refine ⟨_, y4, Or.inl ⟨iruns_seq xs q _ N4 _ _ _ _ _ _ (iruns_seq xs q _ N3 _ _ _ _ _ _ R012 R3) R4,
          fun _ => gt, p4, ?_, fun i a _ => (k4 i a).trans (W3 i a)⟩⟩
        rw [k4 F (Found.Pnp1289.hcd' _ _ hPF), W3 F (Found.Pnp1289.hcd' _ _ hPF)]; exact h0

end Found.Pnp1638

#print axioms Found.Pnp1638.ord_runD
