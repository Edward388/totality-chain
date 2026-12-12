/-
  ym/SU2Char — T45, S2: SU(2) characters χ_n = U_n (Chebyshev, second kind) and their orthonormality under the
  algebraic Haar integral of S1.

  As polynomials in y = tr U (coefficient lists over any commutative ring):
    chiC 0 = 1, chiC 1 = y, chiC (n+2) = y·chiC (n+1) − chiC n        (χ_n(U) = U_n(tr U/2) = sin((n+1)θ)/sin θ)
    chi_rec        ev (χ_{n+2}) y + ev (χ_n) y = y · ev (χ_{n+1}) y      (χ_1 χ_{n+1} = χ_{n+2} + χ_n)
    walk_chi       Σ_i (χ_k)_i · P(m+i, s, 0) = P(m, s, k)            (the characters diagonalise the walk)
    invariance     I χ_n = δ_{n0}                                       (Haar invariance on class functions)
    orthogonality  I(χ_k χ_n) = δ_{kn}
    positivity     I(p · p) = Σ_k a_k² ≥ 0 for every p = Σ_k a_k χ_k
  All from the Catalan moments of S1; no analysis.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.SU2Haar

namespace SU2Char

open DetChain SU2Haar

variable {R : Type} (K : CRing R)

/-- `dot m p f = Σ_i p_i f(m+i)` -/
def dot : Nat → List R → (Nat → R) → R
  | _, [], _ => K.zero
  | m, c :: p, f => K.add (K.mul c (f m)) (dot (m + 1) p f)

def chiC : Nat → List R
  | 0 => [K.one]
  | 1 => [K.zero, K.one]
  | n + 2 => addL K (K.zero :: chiC (n + 1)) (smulL K (K.neg K.one) (chiC n))

def mulL : List R → List R → List R
  | [], _ => []
  | a :: p, q => addL K (smulL K a q) (K.zero :: mulL p q)

def ev : List R → R → R
  | [], _ => K.zero
  | c :: p, y => K.add c (K.mul y (ev p y))

def cN (n : Nat) : R := LibRing.castN K n

theorem cN_add (a : Nat) : ∀ b, cN K (a + b) = K.add (cN K a) (cN K b)
  | 0 => by show cN K a = K.add (cN K a) K.zero; rw [add_zero']
  | b + 1 => by
    show K.add K.one (cN K (a + b)) = K.add (cN K a) (K.add K.one (cN K b))
    rw [cN_add a b]; lib_ring

/-! ### evaluation and the recurrence -/

theorem ev_addL (y : R) : ∀ p q : List R, ev K (addL K p q) y = K.add (ev K p y) (ev K q y)
  | [], q => by show ev K q y = K.add K.zero _; rw [K.zero_add]
  | a :: p, [] => by show ev K (a :: p) y = K.add _ K.zero; rw [add_zero']
  | a :: p, b :: q => by
    show K.add (K.add a b) (K.mul y (ev K (addL K p q) y)) = K.add (K.add a (K.mul y (ev K p y))) (K.add b (K.mul y (ev K q y)))
    rw [ev_addL y p q]; lib_ring

theorem ev_smulL (c y : R) : ∀ p : List R, ev K (smulL K c p) y = K.mul c (ev K p y)
  | [] => by show K.zero = K.mul c K.zero; rw [mul_zero]
  | a :: p => by
    show K.add (K.mul c a) (K.mul y (ev K (smulL K c p) y)) = K.mul c (K.add a (K.mul y (ev K p y)))
    rw [ev_smulL c y p]; lib_ring

/-- **Character recurrence** χ_1 χ_{n+1} = χ_{n+2} + χ_n. -/
theorem chi_rec (y : R) (n : Nat) :
    K.add (ev K (chiC K (n + 2)) y) (ev K (chiC K n) y) = K.mul y (ev K (chiC K (n + 1)) y) := by
  show K.add (ev K (addL K (K.zero :: chiC K (n + 1)) (smulL K (K.neg K.one) (chiC K n))) y) _ = _
  rw [ev_addL, ev_smulL]
  show K.add (K.add (K.add K.zero (K.mul y (ev K (chiC K (n + 1)) y))) (K.mul (K.neg K.one) (ev K (chiC K n) y)))
    (ev K (chiC K n) y) = _
  lib_ring

/-! ### the functional `dot` -/

theorem dot_addL (f : Nat → R) : ∀ (m : Nat) (p q : List R), dot K m (addL K p q) f = K.add (dot K m p f) (dot K m q f)
  | _, [], q => by show dot K _ q f = K.add K.zero _; rw [K.zero_add]
  | _, a :: p, [] => by show dot K _ (a :: p) f = K.add _ K.zero; rw [add_zero']
  | m, a :: p, b :: q => by
    show K.add (K.mul (K.add a b) (f m)) (dot K (m + 1) (addL K p q) f)
      = K.add (K.add (K.mul a (f m)) (dot K (m + 1) p f)) (K.add (K.mul b (f m)) (dot K (m + 1) q f))
    rw [dot_addL f (m + 1) p q]; lib_ring

theorem dot_smulL (f : Nat → R) (c : R) : ∀ (m : Nat) (p : List R), dot K m (smulL K c p) f = K.mul c (dot K m p f)
  | _, [] => by show K.zero = K.mul c K.zero; rw [mul_zero]
  | m, a :: p => by
    show K.add (K.mul (K.mul c a) (f m)) (dot K (m + 1) (smulL K c p) f) = K.mul c (K.add (K.mul a (f m)) (dot K (m + 1) p f))
    rw [dot_smulL f c (m + 1) p]; lib_ring

theorem dot_shift (f : Nat → R) (m : Nat) (p : List R) : dot K m (K.zero :: p) f = dot K (m + 1) p f := by
  show K.add (K.mul K.zero (f m)) _ = _
  rw [K.mul_comm, mul_zero, K.zero_add]

theorem dot_ext_ge (f g : Nat → R) : ∀ (m : Nat) (p : List R), (∀ j, m ≤ j → f j = g j) → dot K m p f = dot K m p g
  | _, [], _ => rfl
  | m, c :: p, h => by
    show K.add (K.mul c (f m)) (dot K (m + 1) p f) = K.add (K.mul c (g m)) (dot K (m + 1) p g)
    rw [h m (Nat.le_refl m), dot_ext_ge f g (m + 1) p (fun j hj => h j (Nat.le_of_succ_le hj))]

theorem dot_ext (f g : Nat → R) (h : ∀ j, f j = g j) (m : Nat) (p : List R) : dot K m p f = dot K m p g :=
  dot_ext_ge K f g m p (fun j _ => h j)

theorem dot_fadd (f g : Nat → R) : ∀ (m : Nat) (p : List R),
    dot K m p (fun j => K.add (f j) (g j)) = K.add (dot K m p f) (dot K m p g)
  | _, [] => by show K.zero = K.add K.zero K.zero; rw [K.zero_add]
  | m, c :: p => by
    show K.add (K.mul c (K.add (f m) (g m))) (dot K (m + 1) p _)
      = K.add (K.add (K.mul c (f m)) (dot K (m + 1) p f)) (K.add (K.mul c (g m)) (dot K (m + 1) p g))
    rw [dot_fadd f g (m + 1) p]; lib_ring

theorem dot_fsmul (f : Nat → R) (c : R) : ∀ (m : Nat) (p : List R),
    dot K m p (fun j => K.mul c (f j)) = K.mul c (dot K m p f)
  | _, [] => by show K.zero = K.mul c K.zero; rw [mul_zero]
  | m, a :: p => by
    show K.add (K.mul a (K.mul c (f m))) (dot K (m + 1) p _) = K.mul c (K.add (K.mul a (f m)) (dot K (m + 1) p f))
    rw [dot_fsmul f c (m + 1) p]; lib_ring

theorem dot_fzero : ∀ (m : Nat) (p : List R), dot K m p (fun _ => K.zero) = K.zero
  | _, [] => rfl
  | m, c :: p => by
    show K.add (K.mul c K.zero) (dot K (m + 1) p _) = K.zero
    rw [dot_fzero (m + 1) p, mul_zero, K.zero_add]

/-- products: `dot m (p q) f = dot m p (i ↦ dot i q f)` -/
theorem dot_mulL (f : Nat → R) (q : List R) : ∀ (m : Nat) (p : List R),
    dot K m (mulL K p q) f = dot K m p (fun i => dot K i q f)
  | _, [] => rfl
  | m, a :: p => by
    show dot K m (addL K (smulL K a q) (K.zero :: mulL K p q)) f = K.add (K.mul a (dot K m q f)) (dot K (m + 1) p _)
    rw [dot_addL, dot_smulL, dot_shift, dot_mulL f q (m + 1) p]

/-- double sums commute -/
theorem dot_swap (g : Nat → Nat → R) (n : Nat) (q : List R) : ∀ (m : Nat) (p : List R),
    dot K m p (fun i => dot K n q (g i)) = dot K n q (fun j => dot K m p (fun i => g i j))
  | m, [] => (dot_fzero K n q).symm
  | m, a :: p => by
    show K.add (K.mul a (dot K n q (g m))) (dot K (m + 1) p _) = _
    rw [dot_swap g n q (m + 1) p, ← dot_fsmul, ← dot_fadd]
    rfl

/-! ### the characters diagonalise the walk -/

/-- **Σ_i (χ_k)_i P(m+i, s, 0) = P(m, s, k).** -/
theorem walk_chi (s : Nat) : ∀ k m, dot K m (chiC K k) (fun i => cN K (P i s 0)) = cN K (P m s k)
  | 0, m => by
    show K.add (K.mul K.one (cN K (P m s 0))) K.zero = _
    rw [add_zero', K.one_mul]
  | 1, m => by
    show K.add (K.mul K.zero _) (K.add (K.mul K.one (cN K (P (m + 1) s 0))) K.zero) = _
    rw [K.mul_comm K.zero, mul_zero, K.zero_add, add_zero', K.one_mul, (last_step m s).2]
  | k + 2, m => by
    show dot K m (addL K (K.zero :: chiC K (k + 1)) (smulL K (K.neg K.one) (chiC K k))) _ = _
    rw [dot_addL, dot_shift, dot_smulL, walk_chi s (k + 1) (m + 1), walk_chi s k m, (last_step m s).1 k, cN_add]
    lib_ring

/-- moments in `dot` form -/
theorem I_dot (p : List R) : I K p = dot K 0 p (fun i => cN K (P i 0 0)) := by
  suffices h : ∀ m (p : List R), Im K m p = dot K m p (fun i => cN K (P i 0 0)) from h 0 p
  intro m p
  induction p generalizing m with
  | nil => rfl
  | cons c p ih => show K.add _ (Im K (m + 1) p) = K.add _ (dot K (m + 1) p _); rw [ih (m + 1)]; rfl

/-- **Invariance:** I χ_n = δ_{n0}. -/
theorem invariance (n : Nat) : I K (chiC K n) = cN K (dl 0 n) := by
  rw [I_dot, walk_chi K 0 n 0]; rfl

theorem I_mul_dot (p q : List R) : I K (mulL K p q) = dot K 0 p (fun i => dot K i q (fun j => cN K (P j 0 0))) := by
  rw [I_dot, dot_mulL]

/-- **Orthogonality:** I(χ_k χ_n) = δ_{kn}. -/
theorem orthogonality (k n : Nat) : I K (mulL K (chiC K k) (chiC K n)) = cN K (dl n k) := by
  rw [I_mul_dot]
  rw [dot_ext K _ (fun i => cN K (P i n 0)) (fun i => by rw [walk_chi K 0 n i, P_symm]) 0 (chiC K k)]
  rw [walk_chi K n k 0]
  rfl

/-! ### positivity -/

/-- `comboK k a = Σ_j a_j χ_{k+j}` -/
def comboK : Nat → List R → List R
  | _, [] => []
  | k, c :: a => addL K (smulL K c (chiC K k)) (comboK (k + 1) a)

theorem dot_combo (f : Nat → R) (m : Nat) : ∀ (k : Nat) (a : List R),
    dot K m (comboK K k a) f = dot K k a (fun j => dot K m (chiC K j) f)
  | _, [] => rfl
  | k, c :: a => by
    show dot K m (addL K (smulL K c (chiC K k)) (comboK K (k + 1) a)) f = K.add (K.mul c _) (dot K (k + 1) a _)
    rw [dot_addL, dot_smulL, dot_combo f m (k + 1) a]

def ssq : List R → R
  | [] => K.zero
  | c :: a => K.add (K.mul c c) (ssq a)

theorem dl_lt : ∀ j i, j < i → dl j i = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | j + 1, i + 1, h => dl_lt j i (Nat.lt_of_succ_lt_succ h)

theorem dl_gt : ∀ j i, i < j → dl j i = 0
  | j, i, h => by rw [dl_symm]; exact dl_lt i j h

theorem dl_self : ∀ j, dl j j = 1
  | 0 => rfl
  | j + 1 => dl_self j

theorem dot_dl_zero (j : Nat) : ∀ (k : Nat) (a : List R), j < k → dot K k a (fun i => cN K (dl j i)) = K.zero
  | _, [], _ => rfl
  | k, c :: a, h => by
    show K.add (K.mul c (cN K (dl j k))) (dot K (k + 1) a _) = K.zero
    rw [dl_lt j k h, dot_dl_zero j (k + 1) a (Nat.lt_trans h (Nat.lt_succ_self k))]
    show K.add (K.mul c K.zero) K.zero = K.zero
    rw [mul_zero, K.zero_add]

/-- **The diagonal form is a sum of squares.** -/
theorem diag_ssq : ∀ (k : Nat) (a : List R), dot K k a (fun j => dot K k a (fun i => cN K (dl j i))) = ssq K a
  | _, [] => rfl
  | k, c :: a => by
    show K.add (K.mul c (dot K k (c :: a) (fun i => cN K (dl k i)))) (dot K (k + 1) a (fun j => dot K k (c :: a) _))
      = K.add (K.mul c c) (ssq K a)
    have h1 : dot K k (c :: a) (fun i => cN K (dl k i)) = c := by
      show K.add (K.mul c (cN K (dl k k))) (dot K (k + 1) a _) = c
      rw [dl_self, dot_dl_zero K k (k + 1) a (Nat.lt_succ_self k)]
      show K.add (K.mul c (K.add K.one K.zero)) K.zero = c
      rw [add_zero', add_zero', K.mul_comm, K.one_mul]
    have h2 : dot K (k + 1) a (fun j => dot K k (c :: a) (fun i => cN K (dl j i)))
        = dot K (k + 1) a (fun j => dot K (k + 1) a (fun i => cN K (dl j i))) := by
      apply dot_ext_ge
      intro j hj
      show K.add (K.mul c (cN K (dl j k))) _ = _
      rw [dl_gt j k hj]
      show K.add (K.mul c K.zero) _ = _
      rw [mul_zero, K.zero_add]
    rw [h1, h2, diag_ssq (k + 1) a]

/-- **I(p²) = Σ a_k²** for p = Σ_k a_k χ_k. -/
theorem norm_sq (a : List R) : I K (mulL K (comboK K 0 a) (comboK K 0 a)) = ssq K a := by
  rw [I_mul_dot]
  -- inner: dot i A μ0 = Σ_j a_j P(i, j, 0)
  have inner : ∀ i, dot K i (comboK K 0 a) (fun j => cN K (P j 0 0)) = dot K 0 a (fun j => cN K (P i j 0)) := by
    intro i
    rw [dot_combo]
    exact dot_ext K _ _ (fun j => by rw [walk_chi K 0 j i, P_symm]) 0 a
  rw [dot_ext K _ _ inner 0 (comboK K 0 a), dot_swap K (fun i j => cN K (P i j 0)) 0 a 0 (comboK K 0 a)]
  rw [dot_ext K _ (fun j => dot K 0 a (fun i => cN K (dl j i))) (fun j => by
    rw [dot_combo]
    exact dot_ext K _ _ (fun l => by rw [walk_chi K j l 0]; rfl) 0 a) 0 a]
  exact diag_ssq K 0 a

/-- **Positivity of the Haar integral.** -/
theorem positivity (O : YMChain.ORing K) (a : List R) : O.le K.zero (I K (mulL K (comboK K 0 a) (comboK K 0 a))) := by
  rw [norm_sq]
  induction a with
  | nil => exact O.le_refl _
  | cons c a ih =>
    have := O.add_le_add _ _ _ _ (QuatUnit.sq_nn K O c) ih
    rw [K.zero_add] at this; exact this

end SU2Char

#print axioms SU2Char.chi_rec
#print axioms SU2Char.walk_chi
#print axioms SU2Char.invariance
#print axioms SU2Char.orthogonality
#print axioms SU2Char.norm_sq
#print axioms SU2Char.positivity
