/-
  T330 piece 1327. found/Pnp1327 -- dispatching to the block of a stored pc (route (a)-2, step (viii),
  PNP_MAP note 91 progress 45, part (c6): the block simulator of Pnp1305-1306 starts at the address
  adr w L pc = w + 8 min(pc, L) of the simulated pc (exit block L when pc >= L). The pc of a window
  configuration is stored as a number; after its conversion to unary (Pnp1323) the gadget DispAt q o u
  w L jumps there: instruction o + j (j < L) pops u, jumping to w + 8 j when u is empty and to o + j + 1
  otherwise, and o + L jumps to the exit block. disp_run: from k ones in u it reaches adr w L k within
  k + 1 steps, keeping every register but u and leaving at most k ones in u).

  DispAt; disp_from, disp_run.
    * DispAt; disp_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1326

namespace Found.Pnp1327

open Found.Pnp20 (Cfg upd)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_jmp irun1_pop_nil irun1_pop_cons)
open Found.Pnp779 (onesL)
open Found.Pnp1304 (mnL adr mn_lt mn_ge)

structure DispAt (q : List IIns) (o u w L : Nat) : Prop where
  pops : forall j, j < L -> inthI q (o + j) = some (.base (.pop u (w + 8 * j) (o + j + 1) (o + j + 1)))
  ex : inthI q (o + L) = some (.base (.jmp (w + 8 * L)))

theorem disp_from (xs : List (List Bool)) (q : List IIns) (o u w L : Nat) (he : DispAt q o u w L) :
    forall (k j : Nat) (x : Nat -> List Bool), j <= L -> x u = onesL k ->
      Exists fun N => Exists fun y => N <= k + 1 /\ IRuns xs q N (o + j) x (adr w L (j + k)) y /\
        (forall i, Nat.beq i u = false -> y i = x i) /\ (y u).length <= k
  | 0, j, x, hj, hu => by
    cases Nat.lt_or_ge j L with
    | inl hl =>
      refine ⟨1, x, Nat.le_refl 1, ?_, fun _ _ => rfl, by rw [hu]; exact Nat.le_refl 0⟩
      show IRuns xs q 1 (o + j) x (w + 8 * mnL (j + 0) L) x
      rw [Nat.add_zero, mn_lt j L hl]
      exact irun1_pop_nil xs q (o + j) u _ _ _ (he.pops j hl) x hu
    | inr hg =>
      have e : j = L := Nat.le_antisymm hj hg
      refine ⟨1, x, Nat.le_refl 1, ?_, fun _ _ => rfl, by rw [hu]; exact Nat.le_refl 0⟩
      show IRuns xs q 1 (o + j) x (w + 8 * mnL (j + 0) L) x
      rw [Nat.add_zero, mn_ge j L hg, e]
      exact irun1_jmp xs q (o + L) _ he.ex x
  | k + 1, j, x, hj, hu => by
    cases Nat.lt_or_ge j L with
    | inl hl =>
      have s1 := irun1_pop_cons xs q (o + j) u _ _ _ (he.pops j hl) x true (onesL k) hu
      obtain ⟨N, y, hN, R, yk, yl⟩ := disp_from xs q o u w L he k (j + 1) (upd x u (onesL k)) hl (Found.Pnp20.upd_same x u _)
      refine ⟨1 + N, y, ?_, ?_, fun i hi => by rw [yk i hi]; exact Found.Pnp20.upd_other x u i _ hi,
        Nat.le_trans yl (Nat.le_succ k)⟩
      · rw [Nat.add_comm 1 N]; exact Nat.succ_le_succ hN
      · have e : j + 1 + k = j + (k + 1) := Nat.add_right_comm j 1 k
        rw [<- e]
        exact iruns_seq xs q 1 N _ _ _ _ _ _ s1 R
    | inr hg =>
      have e : j = L := Nat.le_antisymm hj hg
      refine ⟨1, x, Nat.succ_le_succ (Nat.zero_le _), ?_, fun _ _ => rfl,
        by rw [hu]; exact Nat.le_of_eq (Found.Pnp1326.len_ones1 (k + 1))⟩
      show IRuns xs q 1 (o + j) x (w + 8 * mnL (j + (k + 1)) L) x
      rw [mn_ge (j + (k + 1)) L (Nat.le_trans hg (Nat.le_add_right j _)), e]
      exact irun1_jmp xs q (o + L) _ he.ex x

/-- From the dispatch start with k ones in u the run reaches the block address of k. -/
theorem disp_run (xs : List (List Bool)) (q : List IIns) (o u w L : Nat) (he : DispAt q o u w L)
    (k : Nat) (x : Nat -> List Bool) (hu : x u = onesL k) :
    Exists fun N => Exists fun y => N <= k + 1 /\ IRuns xs q N o x (adr w L k) y /\
      (forall i, Nat.beq i u = false -> y i = x i) /\ (y u).length <= k := by
  obtain ⟨N, y, hN, R, yk, yl⟩ := disp_from xs q o u w L he k 0 x (Nat.zero_le L) hu
  rw [Nat.zero_add] at R
  exact ⟨N, y, hN, R, yk, yl⟩

end Found.Pnp1327

#print axioms Found.Pnp1327.disp_from
#print axioms Found.Pnp1327.disp_run
