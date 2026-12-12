/-
  lib/AltConv.lean — T46 shared library, cycle 233: signed binomial convolution (coefficients of (1 − x)^n (1 + x)^n = (1 − x²)^n).

  over a commutative ring K, convR f g k = Σ_{i ≤ k} f(i) g(k − i) (subtraction-free recursion), shiftR, and
    alt_conv_even   Σ_{i ≤ 2j} (−1)^i C(n,i) C(n,2j−i) = (−1)^j C(n,j)
    alt_conv_odd    Σ_{i ≤ 2j+1} (−1)^i C(n,i) C(n,2j+1−i) = 0
  (turns LegHasse's H_p(−1) = Σ (−1)^i C(h,i)² into (−1)^(h/2) C(h,h/2) — the bridge between Legendre λ = −1 and x³ − x (agent1 GaussCong).)
  Lean 4 core only, no axioms.
-/
import lib.BinomSym

namespace LibAltConv
open DetChain LibRing LibBinom

variable {R : Type} (K : CRing R)

def convR (f g : Nat → R) : Nat → R
  | 0 => K.mul (f 0) (g 0)
  | k + 1 => K.add (K.mul (f 0) (g (k + 1))) (convR (fun i => f (i + 1)) g k)

def shiftR (f : Nat → R) : Nat → R
  | 0 => K.zero
  | i + 1 => f i

theorem convR_ext : ∀ k (f f' g g' : Nat → R), (∀ i, f i = f' i) → (∀ i, g i = g' i) → convR K f g k = convR K f' g' k
  | 0, f, f', g, g', hf, hg => by show K.mul (f 0) (g 0) = K.mul (f' 0) (g' 0); rw [hf, hg]
  | k + 1, f, f', g, g', hf, hg => by
    show K.add (K.mul (f 0) (g (k + 1))) (convR K (fun i => f (i + 1)) g k)
      = K.add (K.mul (f' 0) (g' (k + 1))) (convR K (fun i => f' (i + 1)) g' k)
    rw [hf, hg, convR_ext k _ (fun i => f' (i + 1)) g g' (fun i => hf (i + 1)) hg]

/-- Linear on both sides: a version with two additions/subtractions instead of conv (a f + b f') (c g + d g'). -/
theorem convR_lin : ∀ k (f f' g g' : Nat → R),
    convR K (fun i => K.add (f i) (K.neg (f' i))) (fun i => K.add (g i) (g' i)) k
      = K.add (K.add (convR K f g k) (convR K f g' k)) (K.neg (K.add (convR K f' g k) (convR K f' g' k)))
  | 0, f, f', g, g' => by
    show K.mul (K.add (f 0) (K.neg (f' 0))) (K.add (g 0) (g' 0))
      = K.add (K.add (K.mul (f 0) (g 0)) (K.mul (f 0) (g' 0))) (K.neg (K.add (K.mul (f' 0) (g 0)) (K.mul (f' 0) (g' 0))))
    lib_ring
  | k + 1, f, f', g, g' => by
    show K.add (K.mul (K.add (f 0) (K.neg (f' 0))) (K.add (g (k + 1)) (g' (k + 1))))
        (convR K (fun i => K.add (f (i + 1)) (K.neg (f' (i + 1)))) (fun i => K.add (g i) (g' i)) k)
      = K.add (K.add (K.add (K.mul (f 0) (g (k + 1))) (convR K (fun i => f (i + 1)) g k))
          (K.add (K.mul (f 0) (g' (k + 1))) (convR K (fun i => f (i + 1)) g' k)))
        (K.neg (K.add (K.add (K.mul (f' 0) (g (k + 1))) (convR K (fun i => f' (i + 1)) g k))
          (K.add (K.mul (f' 0) (g' (k + 1))) (convR K (fun i => f' (i + 1)) g' k))))
    rw [convR_lin k (fun i => f (i + 1)) (fun i => f' (i + 1)) g g']
    generalize convR K (fun i => f (i + 1)) g k = A
    generalize convR K (fun i => f (i + 1)) g' k = B
    generalize convR K (fun i => f' (i + 1)) g k = C'
    generalize convR K (fun i => f' (i + 1)) g' k = D
    lib_ring

theorem convR_shift_l (f g : Nat → R) (k : Nat) : convR K (shiftR K f) g (k + 1) = convR K f g k := by
  show K.add (K.mul K.zero (g (k + 1))) (convR K (fun i => shiftR K f (i + 1)) g k) = convR K f g k
  rw [convR_ext K k (fun i => shiftR K f (i + 1)) f g g (fun _ => rfl) (fun _ => rfl)]; lib_ring

theorem convR_shift_r : ∀ k (f g : Nat → R), convR K f (shiftR K g) (k + 1) = convR K f g k
  | 0, f, g => by
    show K.add (K.mul (f 0) (g 0)) (K.mul (f 1) K.zero) = K.mul (f 0) (g 0); lib_ring
  | k + 1, f, g => by
    show K.add (K.mul (f 0) (g (k + 1))) (convR K (fun i => f (i + 1)) (shiftR K g) (k + 1))
      = K.add (K.mul (f 0) (g (k + 1))) (convR K (fun i => f (i + 1)) g k)
    rw [convR_shift_r k]

theorem convR_zero_left : ∀ k (g : Nat → R), convR K (fun _ => K.zero) g k = K.zero
  | 0, g => by show K.mul K.zero (g 0) = K.zero; lib_ring
  | k + 1, g => by
    show K.add (K.mul K.zero (g (k + 1))) (convR K (fun _ => K.zero) g k) = K.zero
    rw [convR_zero_left k g]; lib_ring

/-- (−1)^i C(n, i) and C(n, i). -/
def A (n i : Nat) : R := K.mul (pw K (K.neg K.one) i) (castN K (C n i))
def B (n i : Nat) : R := castN K (C n i)

theorem A_succ (n : Nat) : ∀ i, A K (n + 1) i = K.add (A K n i) (K.neg (shiftR K (A K n) i))
  | 0 => by
    show K.mul K.one (castN K (C (n + 1) 0)) = K.add (K.mul K.one (castN K (C n 0))) (K.neg K.zero)
    rw [C_zero_right, C_zero_right]; lib_ring
  | i + 1 => by
    show K.mul (K.mul (pw K (K.neg K.one) i) (K.neg K.one)) (castN K (C n i + C n (i + 1)))
      = K.add (K.mul (K.mul (pw K (K.neg K.one) i) (K.neg K.one)) (castN K (C n (i + 1))))
          (K.neg (K.mul (pw K (K.neg K.one) i) (castN K (C n i))))
    rw [castN_add]; lib_ring

theorem B_succ (n : Nat) : ∀ i, B K (n + 1) i = K.add (B K n i) (shiftR K (B K n) i)
  | 0 => by
    show castN K (C (n + 1) 0) = K.add (castN K (C n 0)) K.zero
    rw [C_zero_right, C_zero_right]; lib_ring
  | i + 1 => by
    show castN K (C n i + C n (i + 1)) = K.add (castN K (C n (i + 1))) (castN K (C n i))
    rw [castN_add]; lib_ring

/-- c_{n+1}(k+2) = c_n(k+2) − c_n(k). -/
theorem c_step (n k : Nat) :
    convR K (A K (n + 1)) (B K (n + 1)) (k + 2)
      = K.add (convR K (A K n) (B K n) (k + 2)) (K.neg (convR K (A K n) (B K n) k)) := by
  rw [convR_ext K (k + 2) _ _ _ _ (A_succ K n) (B_succ K n), convR_lin,
    show k + 2 = (k + 1) + 1 from rfl, convR_shift_r, convR_shift_l, convR_shift_l, convR_shift_r]
  generalize convR K (A K n) (B K n) (k + 1) = X
  lib_ring

theorem c_zero (n : Nat) : convR K (A K n) (B K n) 0 = K.one := by
  show K.mul (K.mul K.one (castN K (C n 0))) (castN K (C n 0)) = K.one
  rw [C_zero_right]; lib_ring

theorem c_one (n : Nat) : convR K (A K n) (B K n) 1 = K.zero := by
  show K.add (K.mul (K.mul K.one (castN K (C n 0))) (castN K (C n 1)))
    (K.mul (K.mul (K.mul K.one (K.neg K.one)) (castN K (C n 1))) (castN K (C n 0))) = K.zero
  rw [C_zero_right]; lib_ring

theorem c0_succ (k : Nat) : convR K (A K 0) (B K 0) (k + 1) = K.zero := by
  show K.add (K.mul (A K 0 0) (castN K 0)) (convR K (fun i => A K 0 (i + 1)) (B K 0) k) = K.zero
  rw [convR_ext K k (fun i => A K 0 (i + 1)) (fun _ => K.zero) (B K 0) (B K 0)
    (fun i => by show K.mul _ (castN K 0) = K.zero; show K.mul _ K.zero = K.zero; lib_ring) (fun _ => rfl),
    convR_zero_left K]
  show K.add (K.mul (A K 0 0) K.zero) K.zero = K.zero; lib_ring

theorem step_even (n j : Nat) (e1 : convR K (A K n) (B K n) (2 * j + 2) = K.mul (pw K (K.neg K.one) (j + 1)) (castN K (C n (j + 1))))
    (e0 : convR K (A K n) (B K n) (2 * j) = K.mul (pw K (K.neg K.one) j) (castN K (C n j))) :
    convR K (A K (n + 1)) (B K (n + 1)) (2 * j + 2) = K.mul (pw K (K.neg K.one) (j + 1)) (castN K (C (n + 1) (j + 1))) := by
  rw [c_step, e1, e0]
  show _ = K.mul (K.mul (pw K (K.neg K.one) j) (K.neg K.one)) (castN K (C n j + C n (j + 1)))
  rw [castN_add, show pw K (K.neg K.one) (j + 1) = K.mul (pw K (K.neg K.one) j) (K.neg K.one) from rfl]; lib_ring

theorem step_odd (n j : Nat) (e1 : convR K (A K n) (B K n) (2 * j + 1 + 2) = K.zero)
    (e0 : convR K (A K n) (B K n) (2 * j + 1) = K.zero) :
    convR K (A K (n + 1)) (B K (n + 1)) (2 * j + 1 + 2) = K.zero := by
  rw [c_step, e1, e0, LibRing.neg_zero' K]; exact K.zero_add _

/-- **Σ (−1)^i C(n,i) C(n,k−i)**: (−1)^j C(n,j) for even k = 2j, 0 for odd k. -/
theorem alt_conv : ∀ n j,
    convR K (A K n) (B K n) (2 * j) = K.mul (pw K (K.neg K.one) j) (castN K (C n j))
      ∧ convR K (A K n) (B K n) (2 * j + 1) = K.zero
  | 0, 0 => ⟨by rw [c_zero, C_zero_right]; show K.one = K.mul K.one (castN K 1); lib_ring, c_one K 0⟩
  | n + 1, 0 => ⟨by rw [c_zero, C_zero_right]; show K.one = K.mul K.one (castN K 1); lib_ring, c_one K (n + 1)⟩
  | 0, j + 1 => ⟨by
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by lib_nat, c0_succ]
      show K.zero = K.mul _ (castN K 0); show K.zero = K.mul _ K.zero; lib_ring,
    by rw [show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by lib_nat, c0_succ]⟩
  | n + 1, j + 1 => by
    have ih0 := alt_conv n j
    have ih1 := alt_conv n (j + 1)
    have a : 2 * (j + 1) = 2 * j + 2 := by lib_nat
    rw [a] at ih1 ⊢
    exact ⟨step_even K n j ih1.1 ih0.1, step_odd K n j ih1.2 ih0.2⟩

theorem alt_conv_even (n j : Nat) :
    convR K (A K n) (B K n) (2 * j) = K.mul (pw K (K.neg K.one) j) (castN K (C n j)) := (alt_conv K n j).1
theorem alt_conv_odd (n j : Nat) : convR K (A K n) (B K n) (2 * j + 1) = K.zero := (alt_conv K n j).2

end LibAltConv

#print axioms LibAltConv.convR_lin
#print axioms LibAltConv.convR_shift_r
#print axioms LibAltConv.c_step
#print axioms LibAltConv.c0_succ
#print axioms LibAltConv.step_even
#print axioms LibAltConv.step_odd
#print axioms LibAltConv.convR_zero_left
#print axioms LibAltConv.alt_conv_even
#print axioms LibAltConv.alt_conv_odd
#print axioms LibAltConv.convR_ext
#print axioms LibAltConv.convR_shift_l
#print axioms LibAltConv.A_succ
#print axioms LibAltConv.B_succ
#print axioms LibAltConv.c_zero
#print axioms LibAltConv.c_one
#print axioms LibAltConv.alt_conv
