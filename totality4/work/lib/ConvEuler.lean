/-
  lib/ConvEuler.lean — T46 shared library (G2040–G2042, for agent1 T51): truncated products with factors 1 + c qⁿ
  computed on integer lists, with soundness against LibConvTrunc.prodF, and the Euler product Π (1 − qⁿ) up to q¹⁵.

    spikeL, addL, bL   lists for c qⁿ, sums, and 1 + c qⁿ;  nth_bL: nthD (bL c n) k = binom1 intR c n k
    conv_low_ext       conv a b t depends only on a j for j ≤ t
    prodL_sound        t < T ⇒ nthD (prodL T a l) t = prodF intR f l t   (a agrees with f below T)
    eFrom s k          [(s, −1), …, (s+k−1, −1)];  eFrom_append, allGt_eFrom
    euler15            the first 16 coefficients of Π_{n=1}^{15} (1 − qⁿ) by `decide`
    euler_coef         for every N ≥ 15 and t ≤ 15: [q^t] Π_{n=1}^{N} (1 − qⁿ) = (1, −1, −1, 0, 0, 1, 0, 1, 0, 0, 0, 0, −1, 0, 0, −1)_t
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConvList

namespace LibConvEuler
open DetChain LibRing LibConvAnti LibConvTrunc LibConvProd LibConvList

def spikeL (c : Int) : Nat → List Int
  | 0 => [c]
  | n + 1 => 0 :: spikeL c n

def addL : List Int → List Int → List Int
  | [], l => l
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x + y) :: addL xs ys

def bL (c : Int) (n : Nat) : List Int := addL (spikeL 1 0) (spikeL c n)

theorem nth_spikeL (c : Int) : ∀ n k, nthD (spikeL c n) k = spike LibInt.intR c n k
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | n + 1, k + 1 => nth_spikeL c n k

theorem nth_addL : ∀ (a b : List Int) k, nthD (addL a b) k = LibInt.intR.add (nthD a k) (nthD b k)
  | [], b, k => by
    show nthD b k = LibInt.intR.add LibInt.intR.zero (nthD b k)
    generalize nthD b k = x; lib_ring
  | x :: _, [], 0 => by
    show x = LibInt.intR.add x LibInt.intR.zero
    lib_ring
  | x :: xs, [], k + 1 => by
    show nthD xs k = LibInt.intR.add (nthD xs k) LibInt.intR.zero
    generalize nthD xs k = y; lib_ring
  | _ :: _, _ :: _, 0 => rfl
  | _ :: xs, _ :: ys, k + 1 => nth_addL xs ys k

theorem nth_bL (c : Int) (n k : Nat) : nthD (bL c n) k = binom1 LibInt.intR c n k := by
  unfold bL; rw [nth_addL, nth_spikeL, nth_spikeL]; rfl

theorem conv_low_ext {R : Type} (K : CRing R) (b : Nat → R) :
    ∀ t (a a' : Nat → R), (∀ j, j ≤ t → a j = a' j) → conv K a b t = conv K a' b t
  | 0, a, a', h => by show K.mul (a 0) (b 0) = K.mul (a' 0) (b 0); rw [h 0 (Nat.le_refl 0)]
  | t + 1, a, a', h => by
    show K.add (K.mul (a 0) (b (t + 1))) (conv K (fun i => a (i + 1)) b t)
      = K.add (K.mul (a' 0) (b (t + 1))) (conv K (fun i => a' (i + 1)) b t)
    rw [h 0 (Nat.zero_le _), conv_low_ext K b t (fun i => a (i + 1)) (fun i => a' (i + 1))
      (fun j hj => h (j + 1) (Nat.succ_le_succ hj))]

/-- product with the factors 1 + c qⁿ on lists, truncated to T coefficients -/
def prodL (T : Nat) : List Int → List (Nat × Int) → List Int
  | a, [] => a
  | a, p :: l => prodL T (mulT T a (bL p.2 p.1)) l

/-- **Soundness of the list product.** -/
theorem prodL_step (T : Nat) (p : Nat × Int) (a : List Int) (f : Nat → Int) (h : ∀ j, j < T → nthD a j = f j)
    (j : Nat) (hj : j < T) :
    nthD (mulT T a (bL p.2 p.1)) j = conv LibInt.intR f (binom1 LibInt.intR p.2 p.1) j := by
  rw [mulT_sound T a _ j hj, conv_ext_r LibInt.intR _ _ _ (nth_bL p.2 p.1) j]
  exact conv_low_ext LibInt.intR _ j _ _ (fun i hi => h i (Nat.lt_of_le_of_lt hi hj))

theorem prodL_sound (T : Nat) (l : List (Nat × Int)) : ∀ (a : List Int) (f : Nat → Int),
    (∀ j, j < T → nthD a j = f j) → ∀ t, t < T → nthD (prodL T a l) t = prodF LibInt.intR f l t := by
  induction l with
  | nil => intro a f h t ht; exact h t ht
  | cons p l ih =>
    intro a f h t ht
    exact ih (mulT T a (bL p.2 p.1)) (conv LibInt.intR f (binom1 LibInt.intR p.2 p.1)) (prodL_step T p a f h) t ht

def eFrom (s : Nat) : Nat → List (Nat × Int)
  | 0 => []
  | k + 1 => (s, -1) :: eFrom (s + 1) k

theorem eFrom_append (s a : Nat) : ∀ b, eFrom s (a + b) = eFrom s a ++ eFrom (s + a) b := by
  induction a generalizing s with
  | zero => intro b; rw [Nat.zero_add, Nat.add_zero]; rfl
  | succ a ih =>
    intro b
    rw [Nat.succ_add]
    show (s, -1) :: eFrom (s + 1) (a + b) = (s, -1) :: (eFrom (s + 1) a ++ eFrom (s + (a + 1)) b)
    rw [ih (s + 1) b, show s + 1 + a = s + (a + 1) by lib_nat]

theorem allGt_eFrom (T : Nat) : ∀ k s, T < s → AllGt T (eFrom s k)
  | 0, _, _ => trivial
  | k + 1, s, h => ⟨h, allGt_eFrom T k (s + 1) (Nat.lt_succ_of_lt h)⟩

theorem euler15 : prodL 16 [1] (eFrom 1 15) = [1, -1, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1, 0, 0, -1] := by decide +kernel

/-- **Euler's product up to q¹⁵, for every N ≥ 15.** -/
theorem euler_coef (k t : Nat) (ht : t ≤ 15) :
    prodF LibInt.intR (nthD [1]) (eFrom 1 (15 + k)) t = nthD [1, -1, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1, 0, 0, -1] t := by
  rw [eFrom_append 1 15 k, prefix_stable LibInt.intR 15 _ _ _ (allGt_eFrom 15 k 16 (Nat.lt_succ_self 15)) t ht,
    ← prodL_sound 16 (eFrom 1 15) [1] (nthD [1]) (fun _ _ => rfl) t (Nat.lt_succ_of_le ht), euler15]

end LibConvEuler

#print axioms LibConvEuler.nth_bL
#print axioms LibConvEuler.conv_low_ext
#print axioms LibConvEuler.prodL_step
#print axioms LibConvEuler.prodL_sound
#print axioms LibConvEuler.eFrom_append
#print axioms LibConvEuler.euler15
#print axioms LibConvEuler.euler_coef

#print axioms LibConvEuler.nth_spikeL
#print axioms LibConvEuler.nth_addL
#print axioms LibConvEuler.allGt_eFrom
