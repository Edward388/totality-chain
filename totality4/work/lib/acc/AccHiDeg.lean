/-
  lib/acc/AccHiDeg.lean — T46 shared library, P vs NP cell 5' (round 588, Yu ladder Y4f). Low-degree vanishing in
  K[x]/(x_i^2) (nested pairs): Hi f m says f has no monomial of degree < m; Hi is additive, monotone and
  multiplicative (hi_mul: Hi f a, Hi g b => Hi (f g) (a+b)); linear forms have Hi 1, so PS B has Hi 2|B| and degree
  <= 2|B|. tr D f keeps the monomials of degree <= D (degLe_tr, hi_sub_tr), and an element of degree <= D with no
  monomial of degree <= D is zero (low_zero). Used to give the multiplier d in f = d * PS U a controlled degree.
    Hi, hi_any0, hi_zero, hi_add, hi_neg, hi_mono, hi_mul, hi_lin, hi_PS, degLe_PS, tr, degLe_tr, hi_sub_tr, low_zero
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccQG
namespace LibAccHiDeg
set_option autoImplicit false
open DetChain
open LibAccSqZero (Sq sqR cst)
open LibAccTopDeg (degLe degLe_zero degLe_add degLe_mono)
open LibAccALMTop (lin degLe_lin)
open LibAccThm5Lin (degLe_mul0)
open LibAccQG (PS)

variable {R : Type} (K : CRing R)

/-- No monomial of degree < m. -/
def Hi : (n : Nat) → Sq R n → Nat → Prop
  | 0, c, m => match m with
    | 0 => True
    | _ + 1 => c = K.zero
  | n + 1, f, m => Hi n f.1 m ∧ Hi n f.2 (m - 1)

theorem hi_any0 : ∀ n (f : Sq R n), Hi K n f 0
  | 0, _ => trivial
  | n + 1, f => ⟨hi_any0 n f.1, hi_any0 n f.2⟩

theorem hi_zero : ∀ n m, Hi K n (sqR K n).zero m
  | 0, 0 => trivial
  | 0, _ + 1 => rfl
  | n + 1, m => ⟨hi_zero n m, hi_zero n (m - 1)⟩

theorem hi_add : ∀ n (f g : Sq R n) m, Hi K n f m → Hi K n g m → Hi K n ((sqR K n).add f g) m
  | 0, _, _, 0, _, _ => trivial
  | 0, f, g, _ + 1, hf, hg => by
    show K.add f g = K.zero
    have e1 : f = K.zero := hf
    have e2 : g = K.zero := hg
    rw [e1, e2]; lib_ring
  | n + 1, f, g, m, hf, hg => ⟨hi_add n f.1 g.1 m hf.1 hg.1, hi_add n f.2 g.2 (m - 1) hf.2 hg.2⟩

theorem hi_neg : ∀ n (f : Sq R n) m, Hi K n f m → Hi K n ((sqR K n).neg f) m
  | 0, _, 0, _ => trivial
  | 0, f, _ + 1, hf => by
    show K.neg f = K.zero
    have e : f = K.zero := hf
    rw [e]; lib_ring
  | n + 1, f, m, hf => ⟨hi_neg n f.1 m hf.1, hi_neg n f.2 (m - 1) hf.2⟩

theorem hi_mono : ∀ n (f : Sq R n) m m', m' ≤ m → Hi K n f m → Hi K n f m'
  | 0, _, _, 0, _, _ => trivial
  | 0, _, 0, _ + 1, h, _ => absurd h (Nat.not_succ_le_zero _)
  | 0, _, _ + 1, _ + 1, _, hf => hf
  | n + 1, f, m, m', h, hf => ⟨hi_mono n f.1 m m' h hf.1, hi_mono n f.2 (m - 1) (m' - 1) (Nat.sub_le_sub_right h 1) hf.2⟩

theorem pred_add (a b : Nat) : a + b - 1 ≤ a + (b - 1) := by
  cases b with
  | zero => exact Nat.sub_le a 1
  | succ b => exact Nat.le_refl _

theorem add_pred (a b : Nat) : a + b - 1 ≤ (a - 1) + b := by
  cases a with
  | zero => show 0 + b - 1 ≤ 0 + b; exact Nat.sub_le _ 1
  | succ a => rw [Nat.succ_add]; exact Nat.le_refl _

/-- **Multiplicativity.** -/
theorem hi_mul : ∀ n (f g : Sq R n) a b, Hi K n f a → Hi K n g b → Hi K n ((sqR K n).mul f g) (a + b)
  | 0, f, g, a, b, hf, hg => by
    cases a with
    | zero =>
      cases b with
      | zero => trivial
      | succ b =>
        show K.mul f g = K.zero
        have e : g = K.zero := hg
        rw [e]; lib_ring
    | succ a =>
      have e : f = K.zero := hf
      show Hi K 0 (K.mul f g) (a + 1 + b)
      rw [Nat.succ_add]
      show K.mul f g = K.zero
      rw [e]; lib_ring
  | n + 1, f, g, a, b, hf, hg => by
    refine ⟨hi_mul n f.1 g.1 a b hf.1 hg.1, ?_⟩
    show Hi K n ((sqR K n).add ((sqR K n).mul f.1 g.2) ((sqR K n).mul f.2 g.1)) (a + b - 1)
    exact hi_add K n _ _ _ (hi_mono K n _ _ _ (pred_add a b) (hi_mul n f.1 g.2 a (b - 1) hf.1 hg.2))
      (hi_mono K n _ _ _ (add_pred a b) (hi_mul n f.2 g.1 (a - 1) b hf.2 hg.1))

theorem hi_lin (c : Nat → R) : ∀ n, Hi K n (lin K c n) 1
  | 0 => rfl
  | n + 1 => ⟨hi_lin c n, hi_any0 K n _⟩

theorem hi_PS (N : Nat) : ∀ B : List (Nat → R), Hi K N (PS K N B) (2 * B.length)
  | [] => hi_any0 K N _
  | b :: B => by
    show Hi K N ((sqR K N).mul ((sqR K N).mul (lin K b N) (lin K b N)) (PS K N B)) (2 * B.length + 2)
    have h := hi_mul K N _ _ 2 (2 * B.length) (hi_mul K N _ _ 1 1 (hi_lin K b N) (hi_lin K b N)) (hi_PS N B)
    rw [Nat.add_comm 2 (2 * B.length)] at h; exact h

theorem degLe_PS (N : Nat) : ∀ B : List (Nat → R), degLe K N (PS K N B) (2 * B.length)
  | [] => by
    show degLe K N (sqR K N).one 0
    rw [LibAccALMTop.one_eq0]; exact LibAccALMTop.degLe_cst K _ N
  | b :: B => by
    show degLe K N ((sqR K N).mul ((sqR K N).mul (lin K b N) (lin K b N)) (PS K N B)) (2 * B.length + 2)
    have h := degLe_mul0 K N _ _ 2 (2 * B.length) (degLe_mul0 K N _ _ 1 1 (degLe_lin K b N) (degLe_lin K b N)) (degLe_PS N B)
    rw [Nat.add_comm 2 (2 * B.length)] at h; exact h

/-- Truncation to degree <= D. -/
def tr : (n : Nat) → Nat → Sq R n → Sq R n
  | 0, _, c => c
  | n + 1, D, f => (tr n D f.1, match D with
    | 0 => (sqR K n).zero
    | D + 1 => tr n D f.2)

theorem degLe_tr : ∀ n D (f : Sq R n), degLe K n (tr K n D f) D
  | 0, _, _ => trivial
  | n + 1, 0, f => ⟨degLe_tr n 0 f.1, rfl⟩
  | n + 1, D + 1, f => ⟨degLe_tr n (D + 1) f.1, degLe_tr n D f.2⟩

theorem hi_sub_tr : ∀ n D (f : Sq R n), Hi K n ((sqR K n).add f ((sqR K n).neg (tr K n D f))) (D + 1)
  | 0, _, f => by show K.add f (K.neg f) = K.zero; lib_ring
  | n + 1, 0, f => by
    refine ⟨hi_sub_tr n 0 f.1, ?_⟩
    exact hi_any0 K n _
  | n + 1, D + 1, f => ⟨hi_sub_tr n (D + 1) f.1, hi_sub_tr n D f.2⟩

/-- **Low-degree vanishing.** -/
theorem low_zero : ∀ n (f : Sq R n) D, degLe K n f D → Hi K n f (D + 1) → f = (sqR K n).zero
  | 0, _, _, _, hh => hh
  | n + 1, f, 0, hd, hh => by
    have e1 := low_zero n f.1 0 hd.1 hh.1
    have e2 : f.2 = (sqR K n).zero := hd.2
    show f = ((sqR K n).zero, (sqR K n).zero)
    exact Eq.trans (show f = (f.1, f.2) from rfl) (by rw [e1, e2])
  | n + 1, f, D + 1, hd, hh => by
    have e1 := low_zero n f.1 (D + 1) hd.1 hh.1
    have e2 := low_zero n f.2 D hd.2 hh.2
    show f = ((sqR K n).zero, (sqR K n).zero)
    exact Eq.trans (show f = (f.1, f.2) from rfl) (by rw [e1, e2])

end LibAccHiDeg

#print axioms LibAccHiDeg.Hi
#print axioms LibAccHiDeg.hi_any0
#print axioms LibAccHiDeg.hi_zero
#print axioms LibAccHiDeg.hi_add
#print axioms LibAccHiDeg.hi_neg
#print axioms LibAccHiDeg.hi_mono
#print axioms LibAccHiDeg.pred_add
#print axioms LibAccHiDeg.add_pred
#print axioms LibAccHiDeg.hi_mul
#print axioms LibAccHiDeg.hi_lin
#print axioms LibAccHiDeg.hi_PS
#print axioms LibAccHiDeg.degLe_PS
#print axioms LibAccHiDeg.tr
#print axioms LibAccHiDeg.degLe_tr
#print axioms LibAccHiDeg.hi_sub_tr
#print axioms LibAccHiDeg.low_zero
