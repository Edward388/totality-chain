/-
  T330 piece 1336. found/Pnp1336 -- several fields of the witness in a row (route (a)-2, step (viii),
  PNP_MAP note 91 progress 46, part (c2): the record of one simulated register in one block is a row
  of fields of the same width w (the skips and counts of the window, Pnp1328). FldsAt q o k G D m
  places m field readers (Pnp1335) one after another, field j onto register D j. flds_run: from the
  binary position l, field j gets rdL k (binV l + j w) w, the position ends at binV l + m w, and with
  the potential 6 ones of the position the cost is N + 6 ones (y (G + 3)) <= m (21 w + 3) + 6 ones l;
  the supply is kept, the other work registers are empty again, and every register outside
  G .. G + 4 and the D j is kept).

  FldsAt, e_m, flds_run.
    * FldsAt; flds_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1335
import found.Owf117

namespace Found.Pnp1336

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp819 (ones)
open Found.Pnp1289 (rdL hcd')
open Found.Pnp1335 (FldAt fld_run)

def FldsAt (q : List IIns) (o k G : Nat) (D : Nat -> Nat) (m : Nat) : Prop :=
  forall j, j < m -> FldAt q (o + 25 * j) k G (D j)

theorem e_m (N1 N2 P1 P2 Q m w : Nat) (h1 : N1 + P1 <= m * (21 * w + 3) + Q) (h2 : N2 + P2 <= 21 * w + 3 + P1) :
    N1 + N2 + P2 <= (m + 1) * (21 * w + 3) + Q := by
  have a : N1 + N2 + P2 + P1 <= m * (21 * w + 3) + Q + (21 * w + 3 + P1) := by
    have e : N1 + N2 + P2 + P1 = (N1 + P1) + (N2 + P2) := by lib_nat
    rw [e]; exact Nat.add_le_add h1 h2
  have f : m * (21 * w + 3) + Q + (21 * w + 3 + P1) = (m + 1) * (21 * w + 3) + Q + P1 := by lib_nat
  rw [f] at a
  exact Found.Owf117.cancel_r _ _ _ a

/-- m fields of the witness in a row. -/
theorem flds_run (xs : List (List Bool)) (q : List IIns) (o k G : Nat) (D : Nat -> Nat) (w : Nat) :
    forall (m : Nat), FldsAt q o k G D m -> (forall i j, i < m -> j <= 4 -> Nat.beq (D i) (G + j) = false) ->
    (forall i j, i < j -> j < m -> Nat.beq (D i) (D j) = false) -> forall (l : List Bool) (x : Nat -> List Bool),
      x (G + 0) = onesL w -> x (G + 1) = [] -> x (G + 2) = [] -> x (G + 3) = l -> x (G + 4) = [] ->
      Exists fun N => Exists fun y => N + 6 * ones (y (G + 3)) <= m * (21 * w + 3) + 6 * ones l /\
        IRuns xs q N o x (o + 25 * m) y /\ y (G + 0) = onesL w /\ y (G + 1) = [] /\ y (G + 2) = [] /\
        binV (y (G + 3)) = binV l + m * w /\ y (G + 4) = [] /\
        (forall j, j < m -> y (D j) = rdL xs k (binV l + j * w) w (x (D j))) /\
        forall i, (forall j, j <= 4 -> Nat.beq i (G + j) = false) -> (forall j, j < m -> Nat.beq i (D j) = false) ->
          y i = x i
  | 0, _, _, _, l, x, h0, h1, h2, h3, h4 => by
    refine ⟨0, x, ?_, ⟨rfl, fun _ => rfl⟩, h0, h1, h2, by rw [h3, Nat.zero_mul]; rfl, h4,
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
    rw [h3, Nat.zero_mul, Nat.zero_add]; exact Nat.le_refl _
  | m + 1, hf, hD, hDD, l, x, h0, h1, h2, h3, h4 => by
    obtain ⟨N1, y1, b1, R1, a0, a1, a2, a3, a4, ad, ak⟩ :=
      flds_run xs q o k G D w m (fun j hj => hf j (Nat.lt_trans hj (Nat.lt_succ_self m)))
        (fun i j hi hj => hD i j (Nat.lt_trans hi (Nat.lt_succ_self m)) hj)
        (fun i j hij hj => hDD i j hij (Nat.lt_trans hj (Nat.lt_succ_self m))) l x h0 h1 h2 h3 h4
    obtain ⟨N2, y, b2, R2, c0, c1, c2, c3, c4, cd, ck, _⟩ := fld_run xs q (o + 25 * m) k G (D m) (hf m (Nat.lt_succ_self m))
      (fun j hj => hD m j (Nat.lt_succ_self m) hj) w (y1 (G + 3)) (y1 (D m)) y1 a0 a1 a2 rfl a4 rfl
    have hm : y1 (D m) = x (D m) := ak (D m) (fun j hj => hD m j (Nat.lt_succ_self m) hj) (fun j hj => hcd' _ _ (hDD j m hj (Nat.lt_succ_self m)))
    refine ⟨N1 + N2, y, e_m N1 N2 _ _ _ m w b1 b2, ?_, c0, c1, c2, ?_, c4, ?_, ?_⟩
    · have e : o + 25 * (m + 1) = o + 25 * m + 25 := by lib_nat
      rw [e]; exact iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2
    · rw [c3, a3]; lib_nat
    · intro j hj
      cases Nat.lt_or_ge j m with
      | inl hlt =>
        rw [ck (D j) (fun i hi => hD j i hj hi) (hDD j m hlt (Nat.lt_succ_self m)), ad j hlt]
      | inr hge =>
        have hjm : j = m := Nat.le_antisymm (Nat.le_of_lt_succ hj) hge
        rw [hjm, cd, a3, hm]
    · intro i hi hiD
      rw [ck i hi (hiD m (Nat.lt_succ_self m)), ak i hi (fun j hj => hiD j (Nat.lt_trans hj (Nat.lt_succ_self m)))]

end Found.Pnp1336

#print axioms Found.Pnp1336.e_m
#print axioms Found.Pnp1336.flds_run
