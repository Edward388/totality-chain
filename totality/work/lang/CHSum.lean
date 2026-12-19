/-
  lang/CHSum — weighted column sums over a commutative ring (LGL P2d-0, K7c, MG9d-3c-3h: the row relation for
  Cayley–Hamilton of the multiplication matrices of a layer). For the sum lang/DetRel.sumW
      sumW w g t r = Σ_(k<t) w_k g_k (r)
  this file proves linearity in the columns (sumW_add, sumW_neg), that only the first t columns matter
  (sumW_congr), vanishing (sumW_zero), the Kronecker case (sumW_kron: one nonzero column j gives w_j g_j (r)),
  pulling a common right factor out of the weights (sumW_scale), and that with the powers θ^k as weights the sum
  is the Horner sum a_0 + θ (a_1 + θ (…)) (sumW_horner).
    horner, sumW_zero, sumW_add, sumW_neg, sumW_congr, sumW_kron, sumW_scale, sumW_horner
  Lean 4 core plus lang/DetRel, lang/NormDvd; proofs by hand (lib_ring), no axioms.
-/
import lang.DetRel
import lang.NormDvd
import lib.RingTac

namespace CHSum

open DetChain LibRing
open DetRel (sumW)

section
variable {R : Type} (K : CRing R)

/-- the Horner sum a_0 + θ (a_1 + θ (… a_(t−1))). -/
def horner (θ : R) : Nat → (Nat → R) → R
  | 0, _ => K.zero
  | t + 1, a => K.add (a 0) (K.mul θ (horner θ t (fun s => a (s + 1))))

theorem sumW_zero (r : Nat) : ∀ (t : Nat) (w : Nat → R) (g : Nat → Nat → R),
    (∀ k, k < t → g k r = K.zero) → sumW K w g t r = K.zero
  | 0, _, _, _ => rfl
  | t + 1, w, g, h => by
    show K.add (K.mul (w 0) (g 0 r)) (sumW K (fun k => w (k + 1)) (fun k => g (k + 1)) t r) = K.zero
    rw [h 0 (Nat.zero_lt_succ t),
      sumW_zero r t (fun k => w (k + 1)) (fun k => g (k + 1)) (fun k hk => h (k + 1) (Nat.succ_lt_succ hk))]
    lib_ring

theorem sumW_add (r : Nat) : ∀ (t : Nat) (w : Nat → R) (g g' : Nat → Nat → R),
    sumW K w (fun k r => K.add (g k r) (g' k r)) t r = K.add (sumW K w g t r) (sumW K w g' t r)
  | 0, _, _, _ => (K.zero_add K.zero).symm
  | t + 1, w, g, g' => by
    show K.add (K.mul (w 0) (K.add (g 0 r) (g' 0 r)))
        (sumW K (fun k => w (k + 1)) (fun k r => K.add (g (k + 1) r) (g' (k + 1) r)) t r)
      = K.add (K.add (K.mul (w 0) (g 0 r)) (sumW K (fun k => w (k + 1)) (fun k => g (k + 1)) t r))
          (K.add (K.mul (w 0) (g' 0 r)) (sumW K (fun k => w (k + 1)) (fun k => g' (k + 1)) t r))
    rw [sumW_add r t (fun k => w (k + 1)) (fun k => g (k + 1)) (fun k => g' (k + 1))]
    lib_ring

theorem sumW_neg (r : Nat) : ∀ (t : Nat) (w : Nat → R) (g : Nat → Nat → R),
    sumW K w (fun k r => K.neg (g k r)) t r = K.neg (sumW K w g t r)
  | 0, _, _ => by
    show K.zero = K.neg K.zero
    lib_ring
  | t + 1, w, g => by
    show K.add (K.mul (w 0) (K.neg (g 0 r)))
        (sumW K (fun k => w (k + 1)) (fun k r => K.neg (g (k + 1) r)) t r)
      = K.neg (K.add (K.mul (w 0) (g 0 r)) (sumW K (fun k => w (k + 1)) (fun k => g (k + 1)) t r))
    rw [sumW_neg r t (fun k => w (k + 1)) (fun k => g (k + 1))]
    lib_ring

theorem sumW_congr (r : Nat) : ∀ (t : Nat) (w : Nat → R) (g g' : Nat → Nat → R),
    (∀ k, k < t → g k r = g' k r) → sumW K w g t r = sumW K w g' t r
  | 0, _, _, _, _ => rfl
  | t + 1, w, g, g', h => by
    show K.add (K.mul (w 0) (g 0 r)) (sumW K (fun k => w (k + 1)) (fun k => g (k + 1)) t r)
      = K.add (K.mul (w 0) (g' 0 r)) (sumW K (fun k => w (k + 1)) (fun k => g' (k + 1)) t r)
    rw [h 0 (Nat.zero_lt_succ t),
      sumW_congr r t (fun k => w (k + 1)) (fun k => g (k + 1)) (fun k => g' (k + 1))
        (fun k hk => h (k + 1) (Nat.succ_lt_succ hk))]

/-- **one nonzero column**: Σ_k w_k g_k (r) = w_j g_j (r). -/
theorem sumW_kron (r : Nat) : ∀ (t : Nat) (w : Nat → R) (g : Nat → Nat → R) (j : Nat), j < t →
    (∀ k, k < t → k ≠ j → g k r = K.zero) → sumW K w g t r = K.mul (w j) (g j r)
  | 0, _, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | t + 1, w, g, 0, _, h => by
    show K.add (K.mul (w 0) (g 0 r)) (sumW K (fun k => w (k + 1)) (fun k => g (k + 1)) t r) = K.mul (w 0) (g 0 r)
    rw [sumW_zero K r t (fun k => w (k + 1)) (fun k => g (k + 1))
      (fun k hk => h (k + 1) (Nat.succ_lt_succ hk) (fun e => Nat.noConfusion e))]
    lib_ring
  | t + 1, w, g, j + 1, hj, h => by
    show K.add (K.mul (w 0) (g 0 r)) (sumW K (fun k => w (k + 1)) (fun k => g (k + 1)) t r)
      = K.mul (w (j + 1)) (g (j + 1) r)
    rw [h 0 (Nat.zero_lt_succ t) (fun e => Nat.noConfusion e),
      sumW_kron r t (fun k => w (k + 1)) (fun k => g (k + 1)) j (Nat.lt_of_succ_lt_succ hj)
        (fun k hk hne => h (k + 1) (Nat.succ_lt_succ hk) (fun e => hne (congrArg Nat.pred e)))]
    lib_ring

theorem sumW_scale (θ : R) (r : Nat) : ∀ (t : Nat) (w : Nat → R) (g : Nat → Nat → R),
    sumW K (fun k => K.mul (w k) θ) g t r = K.mul (sumW K w g t r) θ
  | 0, _, _ => by
    show K.zero = K.mul K.zero θ
    lib_ring
  | t + 1, w, g => by
    show K.add (K.mul (K.mul (w 0) θ) (g 0 r)) (sumW K (fun k => K.mul (w (k + 1)) θ) (fun k => g (k + 1)) t r)
      = K.mul (K.add (K.mul (w 0) (g 0 r)) (sumW K (fun k => w (k + 1)) (fun k => g (k + 1)) t r)) θ
    rw [sumW_scale θ r t (fun k => w (k + 1)) (fun k => g (k + 1))]
    lib_ring

/-- **powers of θ as weights give the Horner sum.** -/
theorem sumW_horner (θ : R) (r : Nat) : ∀ (t : Nat) (a : Nat → R),
    sumW K (NormDvd.pw K θ) (fun k _ => a k) t r = horner K θ t a
  | 0, _ => rfl
  | t + 1, a => by
    show K.add (K.mul K.one (a 0)) (sumW K (fun k => K.mul (NormDvd.pw K θ k) θ) (fun k _ => a (k + 1)) t r)
      = K.add (a 0) (K.mul θ (horner K θ t (fun s => a (s + 1))))
    rw [sumW_scale K θ r t (NormDvd.pw K θ) (fun k _ => a (k + 1)), sumW_horner θ r t (fun s => a (s + 1))]
    lib_ring

end

end CHSum

#print axioms CHSum.horner
#print axioms CHSum.sumW_zero
#print axioms CHSum.sumW_add
#print axioms CHSum.sumW_neg
#print axioms CHSum.sumW_congr
#print axioms CHSum.sumW_kron
#print axioms CHSum.sumW_scale
#print axioms CHSum.sumW_horner
