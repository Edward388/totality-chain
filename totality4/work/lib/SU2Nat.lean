/-
  lib/SU2Nat.lean — T46 shared library, cycle 566 (G264): natural-number version of SU(2) character coefficients.

  pcN n k ∈ Nat:  pcN 0 0 = 1, pcN 0 (k+1) = 0, pcN (n+1) 0 = pcN n 1, pcN (n+1) (k+1) = pcN n k + pcN n (k+2)   (ballot numbers)
    pc_cast      in any commutative ring SU2Char2.pc K 1 n k = castN (pcN n k)
    pow_chi_nat  SU(2) (d = 1): tⁿ = Σ_{k≤n} castN (pcN n k) · χ_k   — coefficients are natural numbers (directly for agent3's positive-coefficient test)
    pcN_top      k > n ⇒ pcN n k = 0
  Lean 4 core only, no axioms.
-/
import lib.SU2Adams

namespace LibSU2Nat
open DetChain LibRing LibSU2Char LibSU2Char2

def pcN : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => pcN n 1
  | n + 1, k + 1 => pcN n k + pcN n (k + 2)

theorem pcN_top : ∀ n k, n < k → pcN n k = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    show pcN n k + pcN n (k + 2) = 0
    rw [pcN_top n k (Nat.lt_of_succ_lt_succ h), pcN_top n (k + 2) (Nat.lt_trans (Nat.lt_of_succ_lt_succ h) (Nat.lt_succ_of_lt (Nat.lt_succ_self k)))]

variable {R : Type} (K : CRing R)

theorem pc_cast : ∀ n k, pc K K.one n k = castN K (pcN n k)
  | 0, 0 => by show K.one = K.add K.one K.zero; lib_ring
  | 0, _ + 1 => rfl
  | n + 1, 0 => by
    show K.mul K.one (pc K K.one n 1) = castN K (pcN n 1)
    rw [pc_cast n 1]; generalize castN K (pcN n 1) = c; lib_ring
  | n + 1, k + 1 => by
    show K.add (pc K K.one n k) (K.mul K.one (pc K K.one n (k + 2))) = castN K (pcN n k + pcN n (k + 2))
    rw [pc_cast n k, pc_cast n (k + 2), LibBinom.castN_add]
    generalize castN K (pcN n k) = a; generalize castN K (pcN n (k + 2)) = b; lib_ring

theorem ev_congr (t d : R) (f g : Nat → R) (h : ∀ k, f k = g k) : ∀ N, ev K t d f N = ev K t d g N
  | 0 => rfl
  | N + 1 => by
    show K.add (ev K t d f N) (K.mul (f N) (chi K t d N)) = K.add (ev K t d g N) (K.mul (g N) (chi K t d N))
    rw [ev_congr t d f g h N, h N]

/-- **SU(2): tⁿ = Σ_{k≤n} castN (pcN n k) · χ_k.** -/
theorem pow_chi_nat (t : R) (n : Nat) :
    pw K t n = ev K t K.one (fun k => castN K (pcN n k)) (n + 1) :=
  (pow_chi K t K.one n).trans (ev_congr K t K.one _ _ (fun k => pc_cast K n k) (n + 1))

end LibSU2Nat

#print axioms LibSU2Nat.pcN_top
#print axioms LibSU2Nat.pc_cast
#print axioms LibSU2Nat.pow_chi_nat

#print axioms LibSU2Nat.ev_congr
