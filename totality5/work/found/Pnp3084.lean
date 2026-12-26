/-
  T330 piece 3084. found/Pnp3084 -- H67 route (i), MagU piece MU3c-19a: the length of a loop state.
  A round input with seed list xs, candidate list ys and context enc Y cR has length
  4|cList xs| + 4|Y| + 2|cR| + 2|cList ys| + 12 (inp_len), and a cList code of n strings each of length at most L has
  length at most n(2L + 2) (cList_le). So a loop state's length is bounded by the seed count, the candidate count,
  the string lengths, the point code and the context (state_le).
    * inp_len, cList_le, state_le.
  CIC dependence: none.
-/
import found.Pnp3083
namespace Found.Pnp3084
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Owf140 (enc_len)
open Found.Pnp614 (cList)

theorem ar1 (a b c d : Nat) :
    (a + a + 2 + (b + b + 2 + c)) + (a + a + 2 + (b + b + 2 + c)) + 2 + (d + d + 2 + 0) =
      4 * a + 4 * b + 2 * c + 2 * d + 12 := by lib_nat

/-- **the length of a round input.** -/
theorem inp_len (X Y cR Z : List Bool) :
    (enc (enc X (enc Y cR)) (enc Z [])).length = 4 * X.length + 4 * Y.length + 2 * cR.length + 2 * Z.length + 12 := by
  rw [enc_len, enc_len, enc_len, enc_len]
  exact ar1 X.length Y.length cR.length Z.length

theorem ar2 (x L r n : Nat) (hx : x <= L) (hr : r <= n * (2 * L + 2)) : x + x + 2 + r <= (n + 1) * (2 * L + 2) := by
  have e : (n + 1) * (2 * L + 2) = (L + L + 2) + n * (2 * L + 2) := by lib_nat
  rw [e]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hx hx) (Nat.le_refl 2)) hr

/-- **a cList code of strings of length at most L.** -/
theorem cList_le (L : Nat) : forall xs : List (List Bool), (forall x, List.Mem x xs -> x.length <= L) ->
    (cList (fun x => x) xs).length <= xs.length * (2 * L + 2)
  | [], _ => Nat.zero_le _
  | x :: xs, h => by
    show (enc x (cList (fun x => x) xs)).length <= (xs.length + 1) * (2 * L + 2)
    rw [enc_len]
    exact ar2 _ L _ _ (h x (List.Mem.head xs)) (cList_le L xs (fun y hy => h y (List.Mem.tail x hy)))

theorem ar3 (a b c d A B C D : Nat) (ha : a <= A) (hb : b <= B) (hc : c <= C) (hd : d <= D) :
    4 * a + 4 * b + 2 * c + 2 * d + 12 <= 4 * A + 4 * B + 2 * C + 2 * D + 12 :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 ha) (Nat.mul_le_mul_left 4 hb))
    (Nat.mul_le_mul_left 2 hc)) (Nat.mul_le_mul_left 2 hd)) (Nat.le_refl 12)

/-- **a loop state's length bound.** -/
theorem state_le (xs ys : List (List Bool)) (Y cR : List Bool) (L K : Nat)
    (hx : forall x, List.Mem x xs -> x.length <= L) (hy : forall y, List.Mem y ys -> y.length <= K) :
    (enc (enc (cList (fun x => x) xs) (enc Y cR)) (enc (cList (fun x => x) ys) [])).length <=
      4 * (xs.length * (2 * L + 2)) + 4 * Y.length + 2 * cR.length + 2 * (ys.length * (2 * K + 2)) + 12 := by
  rw [inp_len]
  exact ar3 _ _ _ _ _ _ _ _ (cList_le L xs hx) (Nat.le_refl _) (Nat.le_refl _) (cList_le K ys hy)

end Found.Pnp3084

#print axioms Found.Pnp3084.ar1
#print axioms Found.Pnp3084.inp_len
#print axioms Found.Pnp3084.ar2
#print axioms Found.Pnp3084.cList_le
#print axioms Found.Pnp3084.ar3
#print axioms Found.Pnp3084.state_le
