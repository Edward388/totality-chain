/-
  T330 piece 307. found/Pnp307 -- every clause of the tableau fits the width (route W, step W4c (2)).

  With depth T = 2^L1 and width W = 2^(L1+1) - 1, every time and cell named by a clause of the
  tableau CNF fullA is below 2^(L1+1): window clauses (times t, t + 1 <= T, cells left of j, j,
  j + 1 <= W), bound clauses (t <= T, cell W), the acceptance clause (time T, cells 1, 2, for
  L1 >= 1) and pins (time 0, cells <= W). So these clauses are read back uniquely from their codes
  (Pnp295.encCl_inj). Also lay_far: beyond the input the start row is blank.
    * inR_of, T_lt, W_lt, leftIdx_le, inR_win, inR_bnd, inR_pos, inR_pin, lay_far.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp306
import found.Pnp295

namespace Found.Pnp307

open Found.Pnp9 (pow2 V windows bounds leftIdx)
open Found.Owf295 (val)
open Found.Pnp237 (Mem scl windows_succ scl_local mem_forR)
open Found.Pnp287 (posCl)
open Found.Pnp295 (InR)
open Found.Pnp297 (ones ones_val)
open Found.Pnp302 (pow2_pos pow2_up)

theorem inR_of (L : Nat) : forall cl : List (Bool × V),
    (forall l, Mem l cl -> l.2.1 < pow2 L /\ l.2.2.1 < pow2 L) -> InR L cl
  | [], _ => True.intro
  | l :: ls, h => And.intro (h l (Or.inl rfl)).1 (And.intro (h l (Or.inl rfl)).2
      (inR_of L ls (fun l' hl => h l' (Or.inr hl))))

theorem T_lt (L1 : Nat) : pow2 L1 < pow2 (L1 + 1) := pow2_up L1

theorem W_lt (L1 : Nat) : val (ones (L1 + 1)) < pow2 (L1 + 1) := by
  rw [<- ones_val (L1 + 1)]; exact Nat.lt_succ_self _

theorem leftIdx_le (W : Nat) : forall j, j < W -> leftIdx W j <= W
  | 0, _ => Nat.le_refl W
  | j + 1, h => Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self j) h)

theorem inR_win (delta : List Bool -> Nat -> Bool) (k L1 : Nat) (c : List (Bool × V))
    (h : Mem c (windows delta k (val (ones (L1 + 1))) (pow2 L1))) : InR (L1 + 1) c := by
  have ⟨t, j, b, p, ht, hj, _, _, hc⟩ := windows_succ delta k _ _ c h
  rw [hc]
  apply inR_of
  intro l hl
  have tT : t + 1 <= pow2 L1 := ht
  have hW := W_lt L1
  have hT := T_lt L1
  cases scl_local delta k _ t j b p l hl with
  | inl a =>
    refine And.intro (by rw [a.1]; exact Nat.lt_trans (Nat.lt_of_succ_le tT) hT) ?_
    cases a.2 with
    | inl e => rw [e]; exact Nat.lt_of_le_of_lt (leftIdx_le _ j hj) hW
    | inr o => cases o with
      | inl e => rw [e]; exact Nat.lt_trans hj hW
      | inr e => rw [e]; exact Nat.lt_of_le_of_lt hj hW
  | inr e =>
    rw [e]
    exact And.intro (Nat.lt_of_le_of_lt tT hT) (Nat.lt_trans hj hW)

theorem inR_bnd (k L1 : Nat) (c : List (Bool × V))
    (h : Mem c (bounds k (val (ones (L1 + 1))) (pow2 L1))) : InR (L1 + 1) c := by
  have ⟨t, ht, h1⟩ := mem_forR c _ (pow2 L1 + 1) h
  have ⟨b, _, h2⟩ := mem_forR c _ k h1
  have hc : c = [(false, (t, (val (ones (L1 + 1)), b)))] := match h2 with
    | Or.inl e => e
    | Or.inr f => False.elim f
  rw [hc]
  exact And.intro (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ ht) (T_lt L1)) (And.intro (W_lt L1) True.intro)

theorem inR_pos (L1 N : Nat) (h1 : 1 <= L1) : InR (L1 + 1) (posCl (pow2 L1) [(1, N), (2, N)]) := by
  have h4 : 4 <= pow2 (L1 + 1) := by
    cases L1 with
    | zero => exact absurd h1 (Nat.lt_irrefl 0)
    | succ n =>
      show 2 + 2 <= pow2 (n + 1) + pow2 (n + 1)
      have p2 : 2 <= pow2 (n + 1) := Nat.add_le_add (pow2_pos n) (pow2_pos n)
      exact Nat.add_le_add p2 p2
  have hT := T_lt L1
  have l1 : 1 < 4 := Nat.succ_lt_succ (Nat.zero_lt_succ 2)
  have l2 : 2 < 4 := Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))
  exact And.intro hT (And.intro (Nat.lt_of_lt_of_le l1 h4)
    (And.intro hT (And.intro (Nat.lt_of_lt_of_le l2 h4) True.intro)))

theorem inR_pin (L1 j b : Nat) (v : Bool) (hj : j <= val (ones (L1 + 1))) : InR (L1 + 1) [(v, (0, (j, b)))] :=
  And.intro (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le (pow2_pos L1)) (Nat.le_of_lt (T_lt L1)))
    (And.intro (Nat.lt_of_le_of_lt hj (W_lt L1)) True.intro)

theorem lay_far (D : List Found.Pnp20.Ins) (x : List Bool) (e b : Nat) :
    Found.Pnp44.lay (Found.Pnp294.MZ D) (Found.Pnp294.d0 D x) (x.length + 3 + e) b = false := by
  rw [Found.Pnp306.lay_pin, Found.Pnp306.fp_far]
  exact Found.Pnp306.pinB_off _ _ _ _ b

end Found.Pnp307

#print axioms Found.Pnp307.inR_of
#print axioms Found.Pnp307.T_lt
#print axioms Found.Pnp307.W_lt
#print axioms Found.Pnp307.leftIdx_le
#print axioms Found.Pnp307.inR_win
#print axioms Found.Pnp307.inR_bnd
#print axioms Found.Pnp307.inR_pos
#print axioms Found.Pnp307.inR_pin
#print axioms Found.Pnp307.lay_far
