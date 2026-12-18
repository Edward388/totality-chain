/-
  T330 piece 1674. found/Pnp1674 -- the field list of all records (route (a)-2, PNP_MAP note 91
  progress 323, completeness step H6f): when every record i < n has some eight fields of width W
  meeting a condition Rp i, there is one list of 8 n fields of width W in which the fields of record i
  sit at 8 i, 8 i + 1, ..., 8 i + 7 and meet Rp i (rec_list). The list grows at its end; nthL_app_l
  and nthL_app_r read a list with a tail added. No choice is used: the goal is a proposition.

  len_appL, nthL_app_l, nthL_app_r, allW_app, rec_list.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1653

namespace Found.Pnp1674

set_option autoImplicit false

open Found.Pnp1653 (nthL AllW)

theorem len_appL : forall (a b : List (List Bool)), (a ++ b).length = a.length + b.length
  | [], b => (Nat.zero_add b.length).symm
  | _ :: a, b => by
    show (a ++ b).length + 1 = a.length + 1 + b.length
    rw [len_appL a b, Nat.succ_add]

theorem nthL_app_l : forall (a b : List (List Bool)) (j : Nat), j < a.length -> nthL (a ++ b) j = nthL a j
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: a, b, j + 1, h => nthL_app_l a b j (Nat.lt_of_succ_lt_succ h)

theorem nthL_app_r : forall (a b : List (List Bool)) (j : Nat), nthL (a ++ b) (a.length + j) = nthL b j
  | [], b, j => by rw [show ([] : List (List Bool)).length + j = j from Nat.zero_add j]; rfl
  | x :: a, b, j => by
    have e : (x :: a).length + j = (a.length + j) + 1 := Nat.succ_add a.length j
    rw [e]
    exact nthL_app_r a b j

theorem allW_app (W : Nat) : forall (a b : List (List Bool)), AllW W a -> AllW W b -> AllW W (a ++ b)
  | [], _, _, hb => hb
  | _ :: a, b, ha, hb => ⟨ha.1, allW_app W a b ha.2 hb⟩

/-- One list of the fields of all records. -/
theorem rec_list (W : Nat) (Rp : Nat -> List (List Bool) -> Prop) :
    forall n, (forall i, i < n -> Exists fun L : List (List Bool) => L.length = 8 /\ AllW W L /\ Rp i L) ->
    Exists fun Fs : List (List Bool) => Fs.length = 8 * n /\ AllW W Fs /\
      forall i, i < n -> Exists fun L : List (List Bool) => L.length = 8 /\ Rp i L /\
        forall j, j < 8 -> nthL Fs (8 * i + j) = nthL L j
  | 0, _ => ⟨[], rfl, trivial, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, h => by
    obtain ⟨Fs, hl, hw, hr⟩ := rec_list W Rp n (fun i hi => h i (Nat.lt_succ_of_lt hi))
    obtain ⟨L, l8, lw, lr⟩ := h n (Nat.lt_succ_self n)
    refine ⟨Fs ++ L, ?_, allW_app W Fs L hw lw, fun i hi => ?_⟩
    · rw [len_appL, hl, l8]; rfl
    · cases Nat.lt_or_ge i n with
      | inl il =>
        obtain ⟨L', a, b, c⟩ := hr i il
        refine ⟨L', a, b, fun j hj => ?_⟩
        have q : 8 * i + j < Fs.length := by
          rw [hl]
          exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj (8 * i))
            (show 8 * i + 8 <= 8 * n from Nat.mul_le_mul_left 8 (Nat.succ_le_of_lt il))
        rw [nthL_app_l Fs L _ q]; exact c j hj
      | inr ig =>
        have e : i = n := Nat.le_antisymm (Nat.le_of_lt_succ hi) ig
        rw [e]
        refine ⟨L, l8, lr, fun j _ => ?_⟩
        rw [show 8 * n = Fs.length from hl.symm]
        exact nthL_app_r Fs L j

end Found.Pnp1674

#print axioms Found.Pnp1674.len_appL
#print axioms Found.Pnp1674.nthL_app_l
#print axioms Found.Pnp1674.nthL_app_r
#print axioms Found.Pnp1674.allW_app
#print axioms Found.Pnp1674.rec_list
