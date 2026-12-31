/-
  lib/ConvList.lean — T46 shared library (G2038, for agent1 T51 coefficient checks up to a Sturm bound): a list
  version of the Cauchy product over ℤ that the kernel evaluates directly (`decide`), with its soundness against
  LibConvAnti.conv over LibInt.intR.

    nthD l k        k-th entry of l, 0 past the end
    coefL a b T     the coefficient of q^T in a·b, by the recursion of conv on lists
    rm f N          [f 0, …, f (N−1)];  nth_rm: nthD (rm f N) t = f t for t < N
    mulT N a b      first N coefficients of a·b
    coefL_sound     coefL a b T = conv intR (nthD a) (nthD b) T
    mulT_sound      t < N ⇒ nthD (mulT N a b) t = conv intR (nthD a) (nthD b) t
    demo            (1 − q)·(1 + q + … + q⁹) ≡ 1 up to q⁹ by `decide`
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConvProd

namespace LibConvList
open DetChain LibRing LibConvAnti LibConvSupport

def nthD : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nthD xs n

def coefL : List Int → List Int → Nat → Int
  | [], _, _ => 0
  | x :: _, b, 0 => x * nthD b 0
  | x :: as, b, T + 1 => x * nthD b (T + 1) + coefL as b T

def rm (f : Nat → Int) : Nat → List Int
  | 0 => []
  | N + 1 => f 0 :: rm (fun i => f (i + 1)) N

theorem nth_rm : ∀ N (f : Nat → Int) t, t < N → nthD (rm f N) t = f t
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => rfl
  | N + 1, f, t + 1, h => nth_rm N (fun i => f (i + 1)) t (Nat.lt_of_succ_lt_succ h)

def mulT (N : Nat) (a b : List Int) : List Int := rm (coefL a b) N

theorem conv_nil (b : Nat → Int) (T : Nat) : conv LibInt.intR (nthD []) b T = 0 := by
  rw [conv_anti LibInt.intR T]
  exact anti_zero_of LibInt.intR T _ (fun j k _ => by
    show LibInt.intR.mul LibInt.intR.zero (b k) = LibInt.intR.zero
    generalize b k = x; lib_ring)

theorem coefL_sound : ∀ (a b : List Int) T, coefL a b T = conv LibInt.intR (nthD a) (nthD b) T
  | [], b, T => (conv_nil (nthD b) T).symm
  | _ :: _, _, 0 => rfl
  | x :: as, b, T + 1 => by
    show x * nthD b (T + 1) + coefL as b T = Int.add (Int.mul x (nthD b (T + 1))) (conv LibInt.intR (nthD as) (nthD b) T)
    rw [coefL_sound as b T]; rfl

/-- **Soundness of the list product.** -/
theorem mulT_sound (N : Nat) (a b : List Int) (t : Nat) (ht : t < N) :
    nthD (mulT N a b) t = conv LibInt.intR (nthD a) (nthD b) t := by
  unfold mulT; rw [nth_rm N _ t ht]; exact coefL_sound a b t

/-- Demo: (1 − q)(1 + q + ⋯ + q⁹) = 1 up to q⁹. -/
theorem demo : mulT 10 [1, -1] [1, 1, 1, 1, 1, 1, 1, 1, 1, 1] = [1, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide

theorem demo_coef (t : Nat) (ht : t < 10) (h0 : 0 < t) :
    conv LibInt.intR (nthD [1, -1]) (nthD [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]) t = 0 := by
  rw [← mulT_sound 10 _ _ t ht, demo]
  match t, ht with
  | 0, _ => exact absurd h0 (Nat.lt_irrefl 0)
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | k + 10, h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 10 k))

end LibConvList

#print axioms LibConvList.nth_rm
#print axioms LibConvList.coefL_sound
#print axioms LibConvList.mulT_sound
#print axioms LibConvList.demo
#print axioms LibConvList.demo_coef

#print axioms LibConvList.conv_nil
