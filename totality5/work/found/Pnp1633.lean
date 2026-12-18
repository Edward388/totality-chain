/-
  T330 piece 1633. found/Pnp1633 -- the start pc bound check as a decision (route (a)-2, PNP_MAP note
  91 progress 275, completeness step D2): pops_runD and le_runD are pops_run and le_run (Pnp1522) whose
  reject branch also says why: the popped count is above the bound (L < p). So a start pc within the
  program length passes.

  pops_runD, le_runD.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1522

namespace Found.Pnp1633

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp70 (bsel)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons)
open Found.Pnp1294 (CopyAt copy_run app_nil2)
open Found.Pnp1507 (fr)

open Found.Pnp1522 (LeAt)

/-- The pop chain of the bound check. -/
theorem pops_runD (xs : List (List Bool)) (q : List IIns) (o u v w L Y Nn : Nat) (he : LeAt q o u v w L Y Nn) :
    forall (j i r : Nat) (x : Nat -> List Bool), i + j = L -> x v = onesL r ->
      Exists fun N => Exists fun y =>
        (IRuns xs q N (o + 12 + i) x Y y /\ r <= j /\ y v = [] /\ forall z, Nat.beq z v = false -> y z = x z) \/
        (IRuns xs q N (o + 12 + i) x Nn y /\ j < r)
  | 0, i, r, x, hi, hx => by
    have e : o + 12 + i = o + 12 + L := by rw [<- hi]; rfl
    rw [e]
    cases r with
    | zero => exact ⟨1, x, Or.inl ⟨irun1_pop_nil xs q _ v Y Nn Nn he.ls x hx, Nat.le_refl 0, hx, fun _ _ => rfl⟩⟩
    | succ r => exact ⟨1, _, Or.inr ⟨irun1_pop_cons xs q _ v Y Nn Nn he.ls x true (onesL r) hx, Nat.zero_lt_succ r⟩⟩
  | j + 1, i, r, x, hi, hx => by
    have il : i < L := by
      rw [<- hi]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.succ_le_succ (Nat.le_add_right i j))
    cases r with
    | zero =>
      exact ⟨1, x, Or.inl ⟨irun1_pop_nil xs q _ v Y Nn (o + 12 + i + 1) (he.st i il) x hx, Nat.zero_le _, hx,
        fun _ _ => rfl⟩⟩
    | succ r =>
      have R0 := irun1_pop_cons xs q _ v Y Nn (o + 12 + i + 1) (he.st i il) x true (onesL r) hx
      have hi' : (i + 1) + j = L := by rw [<- hi, Nat.add_assoc, Nat.add_comm 1 j]
      obtain ⟨N1, y1, r1⟩ := pops_runD xs q o u v w L Y Nn he j (i + 1) r (upd x v (onesL r)) hi' (upd_same x v _)
      have e1 : o + 12 + (i + 1) = o + 12 + i + 1 := rfl
      rw [e1] at r1
      cases r1 with
      | inr F => exact ⟨_, y1, Or.inr ⟨iruns_seq xs q 1 N1 _ _ _ _ _ _ R0 F.1, Nat.succ_lt_succ F.2⟩⟩
      | inl OK =>
        obtain ⟨R1, rj, yv, k1⟩ := OK
        exact ⟨_, y1, Or.inl ⟨iruns_seq xs q 1 N1 _ _ _ _ _ _ R0 R1, Nat.succ_le_succ rj, yv,
          fun z hz => (k1 z hz).trans (upd_other x v z _ hz)⟩⟩

/-- The start pc bound check: pass means p <= L, every register as at the start. -/
theorem le_runD (xs : List (List Bool)) (q : List IIns) (o u v w L Y Nn : Nat) (he : LeAt q o u v w L Y Nn)
    (huw : Nat.beq u w = false) (hvw : Nat.beq v w = false) (huv : Nat.beq u v = false) (hvu : Nat.beq v u = false)
    (hwu : Nat.beq w u = false)
    (p : Nat) (x : Nat -> List Bool) (xu : x u = onesL p) (xv : x v = []) (xw : x w = []) :
    Exists fun N => Exists fun y =>
      (IRuns xs q N o x Y y /\ p <= L /\ forall i, y i = x i) \/ (IRuns xs q N o x Nn y /\ L < p) := by
  obtain ⟨N1, y1, _, R1, a1, b1, t1, k1⟩ := copy_run xs q o u v w (o + 12) he.cp huw hvw huv hvu hwu (onesL p) [] x xu xv xw
  rw [app_nil2] at b1
  obtain ⟨N2, y2, r2⟩ := pops_runD xs q o u v w L Y Nn he L 0 p y1 (Nat.zero_add L) b1
  rw [Nat.add_zero] at r2
  cases r2 with
  | inr F => exact ⟨_, y2, Or.inr ⟨iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 F.1, F.2⟩⟩
  | inl OK =>
    obtain ⟨R2, pl, yv, k2⟩ := OK
    refine ⟨_, y2, Or.inl ⟨iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2, pl, fun i => ?_⟩⟩
    apply fr x y2 i v (yv.trans xv.symm)
    intro iv
    rw [k2 i iv]
    apply fr x y1 i u (a1.trans xu.symm)
    intro iu
    apply fr x y1 i w (t1.trans xw.symm)
    intro iw
    exact k1 i iu iv iw

end Found.Pnp1633

#print axioms Found.Pnp1633.pops_runD
#print axioms Found.Pnp1633.le_runD
