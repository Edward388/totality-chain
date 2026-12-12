/-
  lang/ZPRed — coefficient formulas for the list operations used by NumField.redStep / reduce (tool P1b1):
    cf_rep          cf (0^k ++ r) (i + k) = cf r i,  cf (0^k ++ r) i = 0 for i < k
    cf_take         cf (take m p) i = cf p i for i < m, 0 from m on
    cf_negZ         cf (−p) i = − cf p i
    cf_mul_addZ     cf ((q₁ + q₂) g) k = cf (q₁ g) k + cf (q₂ g) k
    cf_mul_rep      cf ((0^k ++ [c]) g) (i + k) = c cf g i, and 0 below k
  Lean 4 core plus lang/ZPDeg3; proofs by hand, no axioms.
-/
import lang.ZPDeg3

namespace ZPRed

open NumField ZPDeg ZPDeg2

theorem cf_rep (r : ZP) : ∀ k i : Nat, cf (List.replicate k 0 ++ r) (i + k) = cf r i
  | 0, _ => rfl
  | k + 1, i => cf_rep r k i

theorem cf_rep_low (r : ZP) : ∀ k i : Nat, i < k → cf (List.replicate k 0 ++ r) i = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | k + 1, i + 1, h => cf_rep_low r k i (Nat.lt_of_succ_lt_succ h)

theorem cf_take_low : ∀ (p : ZP) (m i : Nat), i < m → cf (p.take m) i = cf p i
  | [], 0, _, _ => rfl
  | [], _ + 1, _, _ => rfl
  | _ :: _, 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _ + 1, 0, _ => rfl
  | _ :: p, m + 1, i + 1, h => cf_take_low p m i (Nat.lt_of_succ_lt_succ h)

theorem cf_take_high : ∀ (p : ZP) (m i : Nat), cf (p.take m) (i + m) = 0
  | [], 0, i => cf_nil i
  | [], m + 1, i => cf_nil (i + (m + 1))
  | _ :: _, 0, i => cf_nil i
  | _ :: p, m + 1, i => cf_take_high p m i

theorem cf_negZ : ∀ (p : ZP) (i : Nat), cf (negZ p) i = - cf p i
  | [], i => by
    show cf [] i = - cf [] i
    rw [cf_nil]; lib_int
  | _ :: _, 0 => rfl
  | _ :: p, i + 1 => cf_negZ p i

theorem cf_mul_addZ (g : ZP) : ∀ (q₁ q₂ : ZP) (k : Nat),
    cf (mulZ (addZ q₁ q₂) g) k = cf (mulZ q₁ g) k + cf (mulZ q₂ g) k
  | [], q₂, k => by
    show cf (mulZ q₂ g) k = cf [] k + cf (mulZ q₂ g) k
    rw [cf_nil]; lib_int
  | a :: q₁, [], k => by
    show cf (mulZ (a :: q₁) g) k = cf (mulZ (a :: q₁) g) k + cf [] k
    rw [cf_nil]; lib_int
  | a :: q₁, b :: q₂, k => by
    show cf (mulZ ((a + b) :: addZ q₁ q₂) g) k = cf (mulZ (a :: q₁) g) k + cf (mulZ (b :: q₂) g) k
    rw [cf_mul_cons, cf_mul_cons, cf_mul_cons]
    cases k with
    | zero =>
      show (a + b) * cf g 0 + 0 = (a * cf g 0 + 0) + (b * cf g 0 + 0)
      lib_int
    | succ k =>
      show (a + b) * cf g (k + 1) + cf (mulZ (addZ q₁ q₂) g) k
        = (a * cf g (k + 1) + cf (mulZ q₁ g) k) + (b * cf g (k + 1) + cf (mulZ q₂ g) k)
      rw [cf_mul_addZ g q₁ q₂ k]
      lib_int

theorem cf_mul_rep (c : Int) (g : ZP) : ∀ k i : Nat, cf (mulZ (List.replicate k 0 ++ [c]) g) (i + k) = c * cf g i
  | 0, i => by
    show cf (mulZ [c] g) i = c * cf g i
    rw [cf_mul_cons]
    cases i with
    | zero =>
      show c * cf g 0 + 0 = c * cf g 0
      lib_int
    | succ i =>
      show c * cf g (i + 1) + cf (mulZ [] g) i = c * cf g (i + 1)
      rw [show mulZ [] g = [] from rfl, cf_nil]
      lib_int
  | k + 1, i => by
    show cf (mulZ (0 :: (List.replicate k 0 ++ [c])) g) (i + k + 1) = c * cf g i
    rw [cf_mul_cons]
    show 0 * cf g (i + k + 1) + cf (mulZ (List.replicate k 0 ++ [c]) g) (i + k) = c * cf g i
    rw [cf_mul_rep c g k i]
    lib_int

theorem cf_mul_rep_low (c : Int) (g : ZP) : ∀ k i : Nat, i < k → cf (mulZ (List.replicate k 0 ++ [c]) g) i = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, i, h => by
    show cf (mulZ (0 :: (List.replicate k 0 ++ [c])) g) i = 0
    rw [cf_mul_cons]
    cases i with
    | zero =>
      show 0 * cf g 0 + 0 = 0
      lib_int
    | succ i =>
      show 0 * cf g (i + 1) + cf (mulZ (List.replicate k 0 ++ [c]) g) i = 0
      rw [cf_mul_rep_low c g k i (Nat.lt_of_succ_lt_succ h)]
      lib_int

end ZPRed

#print axioms ZPRed.cf_rep
#print axioms ZPRed.cf_rep_low
#print axioms ZPRed.cf_take_low
#print axioms ZPRed.cf_take_high
#print axioms ZPRed.cf_negZ
#print axioms ZPRed.cf_mul_addZ
#print axioms ZPRed.cf_mul_rep
#print axioms ZPRed.cf_mul_rep_low
