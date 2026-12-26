/-
  T330 piece 2654. found/Pnp2654 -- H67 path (i), piece K6d-7: the counted list with one dummy and the counter bounds.
  A constant-factor counter cannot tell 0 from 1, so it counts the tensor power plus one dummy string:
  dumL S l n tags each entry of tens S l with a leading true and adds the all-false string of the same length.
    * cnt_dum: it has K^l + 1 entries; len_dum: every entry has length l n + 1;
    * d_dum: its number of equal pairs is D^l + 1 (so a distinct S keeps the hypothesis hD of Pnp2644.thr_word).
  counter_bounds: if the threshold answers are right on both sides (Pnp2644) for the count K = E + 1, then the value
  A = 2^(cntB ans M) 2^c satisfies E < A <= 2^(2c+1) (E + 1): the input hlo / hhi of Pnp2652.mag_roundsS with
  beta = 2^(2c+1).
    * zs_len, count_tag, sumL_tag, beqL_self, InL_tag, cnt_dum, len_dum, cnt_false', cnt_tag_dz, cnt_dz_tag, d_dum, counter_bounds.
  CIC dependence: none.
-/
import found.Pnp2653
namespace Found.Pnp2654
set_option autoImplicit false
open Found.Pnp8 (InL)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf8 (sumL)
open Found.Pnp2650 (tens)
open Found.Pnp2646 (cntB)

def zs : Nat -> List Bool
  | 0 => []
  | n + 1 => false :: zs n

theorem zs_len : forall n, (zs n).length = n
  | 0 => rfl
  | n + 1 => congrArg (fun q => q + 1) (zs_len n)

def tagT : List (List Bool) -> List (List Bool)
  | [] => []
  | z :: L => (true :: z) :: tagT L

theorem count_tag (g : List Bool -> Bool) : forall L, count g (tagT L) = count (fun z => g (true :: z)) L
  | [] => rfl
  | z :: L => by
    show count g (tagT L) + _ = count _ L + _
    rw [count_tag g L]

theorem sumL_tag (f : List Bool -> Nat) : forall L, sumL f (tagT L) = sumL (fun z => f (true :: z)) L
  | [] => rfl
  | z :: L => by
    show sumL f (tagT L) + _ = sumL _ L + _
    rw [sumL_tag f L]

theorem beqL_self : forall z : List Bool, beqL z z = true
  | [] => rfl
  | a :: z => by
    show (a == a && beqL z z) = true
    rw [beqL_self z]; cases a <;> rfl

theorem InL_tag (w : List Bool) : forall L, InL w (tagT L) -> Exists fun z => InL z L /\ w = true :: z
  | [], h => nomatch h
  | z :: L, h => by
    cases h with
    | inl e => exact ⟨z, Or.inl rfl, e⟩
    | inr h' =>
      obtain ⟨z', hz, e⟩ := InL_tag w L h'
      exact ⟨z', Or.inr hz, e⟩

/-- The tensor power with each entry tagged by true, plus the all-false dummy. -/
def dumL (S : List (List Bool)) (l n : Nat) : List (List Bool) := tagT (tens S l) ++ [false :: zs (l * n)]

theorem cnt_dum (S : List (List Bool)) (l n : Nat) :
    count (fun _ => true) (dumL S l n) = count (fun _ => true) S ^ l + 1 := by
  show count (fun _ => true) (tagT (tens S l) ++ [false :: zs (l * n)]) = _
  rw [Found.Owf1.count_app, count_tag, Found.Pnp2650.cnt_tens]
  rfl

theorem len_dum (S : List (List Bool)) (l n : Nat) (hS : forall x, InL x S -> x.length = n) :
    forall w, InL w (dumL S l n) -> w.length = l * n + 1 := fun w h => by
  cases Found.Pnp2650.InL_app_inv w _ _ h with
  | inl h1 =>
    obtain ⟨z, hz, e⟩ := InL_tag w _ h1
    rw [e]
    exact congrArg (fun q => q + 1) (Found.Pnp2650.len_tens S n hS l z hz)
  | inr h2 =>
    cases h2 with
    | inl e => rw [e]; exact congrArg (fun q => q + 1) (zs_len (l * n))
    | inr h3 => exact False.elim h3

theorem cnt_false' : forall L : List (List Bool), count (fun _ => false) L = 0
  | [] => rfl
  | _ :: L => by show count _ L + 0 = 0; rw [cnt_false' L]

theorem cnt_tag_dz (q : List Bool) (L : List (List Bool)) : count (fun z' => beqL z' (false :: q)) (tagT L) = 0 := by
  rw [count_tag]
  exact cnt_false' L

theorem cnt_dz_tag (w q : List Bool) : count (fun z' => beqL z' (true :: w)) [false :: q] = 0 := rfl

/-- **Equal pairs: D^l + 1.** -/
theorem d_dum (S : List (List Bool)) (l n : Nat) (hS : forall x, InL x S -> x.length = n) :
    sumL (fun z => count (fun z' => beqL z' z) (dumL S l n)) (dumL S l n) =
      sumL (fun x => count (fun x' => beqL x' x) S) S ^ l + 1 := by
  show sumL (fun z => count (fun z' => beqL z' z) (tagT (tens S l) ++ [false :: zs (l * n)]))
    (tagT (tens S l) ++ [false :: zs (l * n)]) = _
  rw [Found.Owf8.sumL_app, sumL_tag, <- Found.Pnp2650.d_tens S n hS l]
  have e1 : forall w, count (fun z' => beqL z' (true :: w)) (tagT (tens S l) ++ [false :: zs (l * n)]) =
      count (fun z' => beqL z' w) (tens S l) := fun w => by
    rw [Found.Owf1.count_app, cnt_dz_tag, Nat.add_zero, count_tag]
    rfl
  have e2 : count (fun z' => beqL z' (false :: zs (l * n))) (tagT (tens S l) ++ [false :: zs (l * n)]) = 1 := by
    rw [Found.Owf1.count_app, cnt_tag_dz]
    show 0 + (0 + cond (beqL (false :: zs (l * n)) (false :: zs (l * n))) 1 0) = 1
    rw [beqL_self]
    rfl
  rw [Found.Owf10.sumL_congr _ _ e1 (tens S l)]
  show _ + (0 + count (fun z' => beqL z' (false :: zs (l * n))) (tagT (tens S l) ++ [false :: zs (l * n)])) = _
  rw [e2]

/-- **The counter bounds.** -/
theorem counter_bounds (ans : Nat -> Bool) (E c M : Nat) (hc : 1 ≤ c)
    (hlo : forall m, pow2 m * pow2 c ≤ E + 1 -> ans m = true)
    (hhi : forall m, (E + 1) * pow2 c ≤ pow2 m -> ans m = false)
    (hM : (E + 1) * pow2 c ≤ pow2 M) :
    E < pow2 (cntB ans M) * pow2 c /\ pow2 (cntB ans M) * pow2 c ≤ (pow2 c * pow2 c * 2) * (E + 1) := by
  refine ⟨Nat.lt_of_succ_le (Nat.le_of_lt (Found.Pnp2646.approx_lo ans (E + 1) c M hc hlo hM)), ?_⟩
  have h := Found.Pnp2646.approx_hi ans (E + 1) c M (Nat.succ_le_succ (Nat.zero_le E)) hhi
  refine Nat.le_trans (Nat.mul_le_mul_right (pow2 c) h) ?_
  have e : (E + 1) * pow2 c * 2 * pow2 c = (pow2 c * pow2 c * 2) * (E + 1) := by lib_nat
  rw [e]; exact Nat.le_refl _

end Found.Pnp2654

#print axioms Found.Pnp2654.zs_len
#print axioms Found.Pnp2654.count_tag
#print axioms Found.Pnp2654.sumL_tag
#print axioms Found.Pnp2654.beqL_self
#print axioms Found.Pnp2654.InL_tag
#print axioms Found.Pnp2654.cnt_dum
#print axioms Found.Pnp2654.len_dum
#print axioms Found.Pnp2654.cnt_false'
#print axioms Found.Pnp2654.cnt_tag_dz
#print axioms Found.Pnp2654.cnt_dz_tag
#print axioms Found.Pnp2654.d_dum
#print axioms Found.Pnp2654.counter_bounds
