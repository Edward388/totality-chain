/-
  T330 piece 1667. found/Pnp1667 -- the three-way second skip check (route (a)-2, PNP_MAP note 91
  progress 316): Sk1ZT runs Sk1ZZ (Pnp1664: accept on a zero second count, else Sk1Z) and, where Sk1Z
  refuses, clears the work registers R + 6 .. R + 13 (eight pop loops, clrN) and runs SkAAt
  (Pnp1665: the source two segments below). sk1zt_run: from empty work registers it ends at
  bsel (allF n2 || skZ1 ... || skA ...) Y Nn, keeping every register below R + 6 or from R + 14 on.

  le_ex', clrN, Sk1ZT, sk1zt_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1664
import found.Pnp1665

namespace Found.Pnp1667

set_option autoImplicit false

open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp70 (bsel)
open Found.Pnp1354 (allF)
open Found.Pnp1409 (skZ1)
open Found.Pnp1664 (Sk1ZZ sk1zz_run clr_run)
open Found.Pnp1665 (skA SkAAt skA_run Kp kp_tr)

theorem le_ex' {m n : Nat} (h : m <= n) : Exists fun d => n = m + d := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨d + 1, by rw [hd]; rfl⟩

/-- Clearing n consecutive registers with n pop loops. -/
theorem clrN (xs : List (List Bool)) (q : List IIns) (A m : Nat) : forall (n : Nat) (y : Nat -> List Bool),
    (forall j, j < n -> inthI q (m + j) = some (.base (.pop (A + j) (m + j + 1) (m + j) (m + j)))) ->
    Exists fun N => Exists fun z => IRuns xs q N m y (m + n) z /\ (forall j, j < n -> z (A + j) = []) /\
      forall i, (forall j, j < n -> Nat.beq i (A + j) = false) -> z i = y i
  | 0, y, _ => ⟨0, y, ⟨rfl, fun _ => rfl⟩, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | n + 1, y, h => by
    obtain ⟨N, z, R, zc, zk⟩ := clrN xs q A m n y (fun j hj => h j (Nat.lt_succ_of_lt hj))
    obtain ⟨M, z', R', zc', zk'⟩ := clr_run xs q (m + n) (A + n) (m + n + 1) (h n (Nat.lt_succ_self n)) (z (A + n)) z rfl
    refine ⟨N + M, z', iruns_seq xs q _ _ _ _ _ _ _ _ R R', fun j hj => ?_, fun i hi => ?_⟩
    · cases Nat.lt_or_ge j n with
      | inl hl => rw [zk' _ (Found.Pnp1305.nb_lt _ _ (Nat.add_lt_add_left hl A))]; exact zc j hl
      | inr hr =>
        have e : j = n := Nat.le_antisymm (Nat.le_of_lt_succ hj) hr
        rw [e]; exact zc'
    · rw [zk' i (hi n (Nat.lt_succ_self n))]
      exact zk i (fun j hj => hi j (Nat.lt_succ_of_lt hj))

structure Sk1ZT (q : List IIns) (o R e1 e2 o1 a1 a2 a3 a4 a5 a6 a7 a8 a9 m0 b1 b2 b3 b4 b5 b6 b7 Y Nn : Nat) : Prop where
  zz : Sk1ZZ q o R e1 e2 o1 a1 a2 a3 a4 a5 a6 a7 a8 a9 Y m0
  cl : forall j, j < 8 -> inthI q (m0 + j) = some (.base (.pop (R + 6 + j) (m0 + j + 1) (m0 + j) (m0 + j)))
  sa : SkAAt q (m0 + 8) R b1 b2 b3 b4 b5 b6 b7 Y Nn

theorem or_f (a b : Bool) (h : a = false) : (a || b) = b := by rw [h]; rfl

theorem sk1zt_run (xs : List (List Bool)) (q : List IIns)
    (o R e1 e2 o1 a1 a2 a3 a4 a5 a6 a7 a8 a9 m0 b1 b2 b3 b4 b5 b6 b7 Y Nn : Nat)
    (he : Sk1ZT q o R e1 e2 o1 a1 a2 a3 a4 a5 a6 a7 a8 a9 m0 b1 b2 b3 b4 b5 b6 b7 Y Nn)
    (fl dl h0 hi low kb n2 : List Bool) (x : Nat -> List Bool)
    (e0 : x (R + 0) = fl) (e1' : x (R + 1) = dl) (e2' : x (R + 2) = h0) (e3 : x (R + 3) = hi) (e4 : x (R + 4) = low)
    (e5 : x (R + 5) = kb) (e16 : x (R + 16) = n2)
    (hz : forall k, Nat.ble 6 k = true -> Nat.ble (k + 1) 14 = true -> x (R + k) = []) :
    Exists fun N => Exists fun y =>
      IRuns xs q N o x (bsel (allF n2 || skZ1 fl dl h0 hi low kb || skA fl h0 hi low kb) Y Nn) y /\ Kp R x y := by
  obtain ⟨N1, y1, R1, K1⟩ := sk1zz_run xs q o R e1 e2 o1 a1 a2 a3 a4 a5 a6 a7 a8 a9 Y m0 he.zz fl dl h0 hi low kb n2 x
    e0 e1' e2' e3 e4 e5 e16 hz
  cases hB : (allF n2 || skZ1 fl dl h0 hi low kb) with
  | true =>
    rw [hB] at R1
    exact ⟨N1, y1, R1, K1⟩
  | false =>
    rw [hB] at R1
    obtain ⟨N2, y2, R2, zc, zk⟩ := clrN xs q (R + 6) m0 8 y1 he.cl
    have K2 : Kp R x y2 := fun i hi' => by
      rw [zk i (fun j hj => Found.Pnp1398.owz R i (6 + j) (Nat.ble_eq_true_of_le (Nat.le_add_right 6 j))
        (Nat.ble_eq_true_of_le (Nat.succ_le_of_lt (Nat.add_lt_add_left hj 6))) hi' |> fun t => by
          rw [<- Nat.add_assoc] at t; exact t)]
      exact K1 i hi'
    have Z2 : forall k, Nat.ble 6 k = true -> Nat.ble (k + 1) 14 = true -> y2 (R + k) = [] := fun k a b => by
      obtain ⟨j, hj⟩ := le_ex' (Nat.le_of_ble_eq_true a)
      have jl : j < 8 := by
        have t : 6 + j + 1 <= 14 := by rw [<- hj]; exact Nat.le_of_ble_eq_true b
        exact Nat.lt_of_add_lt_add_left (Nat.lt_of_succ_le (show 6 + (j + 1) <= 6 + 8 from t))
      rw [hj, <- Nat.add_assoc]; exact zc j jl
    have V : forall t, t < 6 -> y2 (R + t) = x (R + t) := fun t ht => K2 _ (Or.inl (Nat.add_lt_add_left ht R))
    obtain ⟨N3, y3, R3, K3⟩ := skA_run xs q (m0 + 8) R b1 b2 b3 b4 b5 b6 b7 Y Nn he.sa fl h0 hi low kb y2
      ((V 0 (Nat.le_of_ble_eq_true rfl)).trans e0) ((V 2 (Nat.le_of_ble_eq_true rfl)).trans e2')
      ((V 3 (Nat.le_of_ble_eq_true rfl)).trans e3) ((V 4 (Nat.le_of_ble_eq_true rfl)).trans e4)
      ((V 5 (Nat.le_of_ble_eq_true rfl)).trans e5) Z2
    refine ⟨N1 + (N2 + N3), y3, ?_, kp_tr R x y2 y3 K2 K3⟩
    exact iruns_seq xs q _ _ _ _ _ _ _ _ R1 (iruns_seq xs q _ _ _ _ _ _ _ _ R2 R3)

end Found.Pnp1667

#print axioms Found.Pnp1667.le_ex'
#print axioms Found.Pnp1667.clrN
#print axioms Found.Pnp1667.or_f
#print axioms Found.Pnp1667.sk1zt_run
