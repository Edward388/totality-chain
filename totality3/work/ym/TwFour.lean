/-
  ym/TwFour — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 17): the modes of a closed chain of 2^j sites with
  a phase, by halving.
  e j i, i < 2^j, are the roots of the phase e 0 0: e (j+1) i² = e j i and e (j+1) (2^j + i) = − e (j+1) i, all of absolute value 1.  A j i f is the
  coefficient Σ_n conj(e j i)^n f n, defined by the even and the odd sites.
    pars     **Σ_{i < 2^j} |A j i f|² = 2^j Σ_{n < 2^j} |f n|²**
    shift    **A j i (f(· + 1)) = e j i · A j i f**, when f (n + 2^j) = e 0 0 · f n
    lin      A j i is linear
  So in the coefficients the covariant difference of ym/TwMode is the multiplication by e j i − 1.  No hypothesis on zero divisors, so this can be used
  over the Cauchy reals.  One direction only; the three directions of a box are not put together here.
  Over every commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwMode
import ym.TwCube

namespace TwFour

open YMChain
open SU2Char (cN)
open TwShell (sb sb_eq)
open TwMode (Cx cm ca cn cc cq cxe)

variable {R : Type} (K : DetChain.CRing R)

/-! ## sums -/

/-- the sum over i < n -/
def sn (f : Nat → R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (sn f n) (f n)

theorem sn_cg (f g : Nat → R) : ∀ n, (∀ i, i < n → f i = g i) → sn K f n = sn K g n
  | 0, _ => rfl
  | n + 1, h => by
    show K.add (sn K f n) (f n) = K.add (sn K g n) (g n)
    rw [sn_cg f g n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sn_ad (f : Nat → R) (a : Nat) : ∀ b, sn K f (a + b) = K.add (sn K f a) (sn K (fun i => f (a + i)) b)
  | 0 => by
    show sn K f a = K.add (sn K f a) K.zero
    lib_ring
  | b + 1 => by
    show K.add (sn K f (a + b)) (f (a + b)) = K.add (sn K f a) (K.add (sn K (fun i => f (a + i)) b) (f (a + b)))
    rw [sn_ad f a b]
    lib_ring

theorem sn_pl (f g : Nat → R) : ∀ n, sn K (fun i => K.add (f i) (g i)) n = K.add (sn K f n) (sn K g n)
  | 0 => by
    show K.zero = K.add K.zero K.zero
    lib_ring
  | n + 1 => by
    show K.add (sn K (fun i => K.add (f i) (g i)) n) (K.add (f n) (g n)) = K.add (K.add (sn K f n) (f n)) (K.add (sn K g n) (g n))
    rw [sn_pl f g n]
    lib_ring

/-- even and odd indices -/
theorem sn_eo (g : Nat → R) : ∀ n, sn K g (n + n) = K.add (sn K (fun i => g (i + i)) n) (sn K (fun i => g (i + i + 1)) n)
  | 0 => by
    show K.zero = K.add K.zero K.zero
    lib_ring
  | n + 1 => by
    have e : n + 1 + (n + 1) = n + n + 1 + 1 := by lib_nat
    rw [e]
    show K.add (K.add (sn K g (n + n)) (g (n + n))) (g (n + n + 1)) =
      K.add (K.add (sn K (fun i => g (i + i)) n) (g (n + n))) (K.add (sn K (fun i => g (i + i + 1)) n) (g (n + n + 1)))
    rw [sn_eo g n]
    lib_ring

/-! ## the roots -/

structure Es (e : Nat → Nat → Cx R) : Prop where
  sq : ∀ j i, i < 2 ^ j → cm K (e (j + 1) i) (e (j + 1) i) = e j i
  hf : ∀ j i, i < 2 ^ j → e (j + 1) (2 ^ j + i) = cn K (e (j + 1) i)
  un : ∀ j i, i < 2 ^ j → cq K (e j i) = K.one

/-- the index of the square -/
def lw (j i : Nat) : Nat := match Nat.decLt i (2 ^ j) with
  | isTrue _ => i
  | isFalse _ => sb i (2 ^ j)

theorem lw_lo (j i : Nat) (h : i < 2 ^ j) : lw j i = i := by
  unfold lw
  cases Nat.decLt i (2 ^ j) with
  | isTrue _ => rfl
  | isFalse n => exact absurd h n

theorem lw_hi (j i : Nat) : lw j (2 ^ j + i) = i := by
  unfold lw
  cases Nat.decLt (2 ^ j + i) (2 ^ j) with
  | isTrue h => exact absurd (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h) (Nat.lt_irrefl _)
  | isFalse _ =>
    show sb (2 ^ j + i) (2 ^ j) = i
    rw [Nat.add_comm (2 ^ j) i]
    exact sb_eq i (2 ^ j)

theorem dbl (j : Nat) : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by
  show 2 ^ j * 2 = _
  lib_nat

variable (e : Nat → Nat → Cx R)

theorem neg_sq (w : Cx R) : cm K (cn K w) (cn K w) = cm K w w := by
  cases w
  apply cxe
  · dsimp only [cm, cn]
    lib_ring
  · dsimp only [cm, cn]
    lib_ring

theorem root (h : Es K e) (j i : Nat) (hi : i < 2 ^ (j + 1)) :
    lw j i < 2 ^ j ∧ cm K (e (j + 1) i) (e (j + 1) i) = e j (lw j i) ∧ cq K (e (j + 1) i) = K.one := by
  refine Exists.elim (?_ : ∃ k, k < 2 ^ j ∧ (i = k ∨ i = 2 ^ j + k)) (fun k hk => ?_)
  · cases Nat.lt_or_ge i (2 ^ j) with
    | inl a => exact ⟨i, a, Or.inl rfl⟩
    | inr a =>
      obtain ⟨k, hk⟩ := BoxModes.exi _ _ a
      refine ⟨k, ?_, Or.inr hk.symm⟩
      cases Nat.lt_or_ge k (2 ^ j) with
      | inl b => exact b
      | inr b =>
        rw [dbl, ← hk] at hi
        exact absurd (Nat.lt_of_lt_of_le hi (Nat.add_le_add_left b _)) (Nat.lt_irrefl _)
  · refine ⟨?_, ?_, h.un (j + 1) i hi⟩
    · cases hk.2 with
      | inl a =>
        rw [a, lw_lo j k hk.1]
        exact hk.1
      | inr a =>
        rw [a, lw_hi j k]
        exact hk.1
    · cases hk.2 with
      | inl a =>
        rw [a, lw_lo j k hk.1]
        exact h.sq j k hk.1
      | inr a =>
        rw [a, lw_hi j k, h.hf j k hk.1, neg_sq]
        exact h.sq j k hk.1

/-! ## the coefficients -/

def A : Nat → Nat → (Nat → Cx R) → Cx R
  | 0, _, f => f 0
  | j + 1, i, f => ca K (A j (lw j i) (fun n => f (n + n))) (cm K (cc K (e (j + 1) i)) (A j (lw j i) (fun n => f (n + n + 1))))

theorem A_cg : ∀ j i (f g : Nat → Cx R), (∀ n, f n = g n) → A K e j i f = A K e j i g
  | 0, _, _, _, h => h 0
  | j + 1, i, f, g, h => by
    show ca K (A K e j (lw j i) (fun n => f (n + n))) (cm K (cc K (e (j + 1) i)) (A K e j (lw j i) (fun n => f (n + n + 1)))) = _
    rw [A_cg j (lw j i) (fun n => f (n + n)) (fun n => g (n + n)) (fun n => h _), A_cg j (lw j i) (fun n => f (n + n + 1)) (fun n => g (n + n + 1)) (fun n => h _)]
    rfl

theorem two_sq (w x y : Cx R) (h : cq K w = K.one) :
    K.add (cq K (ca K x (cm K (cc K w) y))) (cq K (ca K x (cm K (cc K (cn K w)) y))) = K.add (K.add (cq K x) (cq K x)) (K.add (cq K y) (cq K y)) := by
  have q : K.add (cq K (ca K x (cm K (cc K w) y))) (cq K (ca K x (cm K (cc K (cn K w)) y))) =
      K.add (K.add (cq K x) (cq K x)) (K.add (K.mul (cq K w) (cq K y)) (K.mul (cq K w) (cq K y))) := by
    cases w
    cases x
    cases y
    dsimp only [cq, ca, cm, cc, cn]
    lib_ring
  rw [q, h, K.one_mul]

/-- **the sum of the squares of the coefficients** -/
theorem pars (h : Es K e) : ∀ j (f : Nat → Cx R), sn K (fun i => cq K (A K e j i f)) (2 ^ j) = K.mul (cN K (2 ^ j)) (sn K (fun n => cq K (f n)) (2 ^ j))
  | 0, f => by
    show K.add K.zero (cq K (f 0)) = K.mul (K.add K.one K.zero) (K.add K.zero (cq K (f 0)))
    generalize cq K (f 0) = x
    lib_ring
  | j + 1, f => by
    have a := pars h j (fun n => f (n + n))
    have b := pars h j (fun n => f (n + n + 1))
    rw [dbl, sn_ad, ← sn_pl, sn_eo K (fun n => cq K (f n)), SU2Char.cN_add]
    have c : sn K (fun i => K.add (cq K (A K e (j + 1) i f)) (cq K (A K e (j + 1) (2 ^ j + i) f))) (2 ^ j) =
        sn K (fun i => K.add (K.add (cq K (A K e j i (fun n => f (n + n)))) (cq K (A K e j i (fun n => f (n + n)))))
          (K.add (cq K (A K e j i (fun n => f (n + n + 1)))) (cq K (A K e j i (fun n => f (n + n + 1)))))) (2 ^ j) :=
      sn_cg K _ _ _ (fun i hi => by
        show K.add (cq K (ca K (A K e j (lw j i) (fun n => f (n + n))) (cm K (cc K (e (j + 1) i)) (A K e j (lw j i) (fun n => f (n + n + 1))))))
          (cq K (ca K (A K e j (lw j (2 ^ j + i)) (fun n => f (n + n))) (cm K (cc K (e (j + 1) (2 ^ j + i))) (A K e j (lw j (2 ^ j + i)) (fun n => f (n + n + 1)))))) = _
        rw [lw_lo j i hi, lw_hi j i, h.hf j i hi]
        exact two_sq K _ _ _ (h.un (j + 1) i (by
          rw [dbl]
          exact Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))))
    rw [c, sn_pl, sn_pl, sn_pl, a, b]
    generalize sn K (fun n => cq K (f (n + n))) (2 ^ j) = x
    generalize sn K (fun n => cq K (f (n + n + 1))) (2 ^ j) = y
    generalize cN K (2 ^ j) = z
    lib_ring

/-- a real multiple -/
def rs (q : R) (x : Cx R) : Cx R := ⟨K.mul q x.a, K.mul q x.b⟩

theorem rs_1 (x : Cx R) : rs K K.one x = x := cxe _ _ (K.one_mul _) (K.one_mul _)

theorem turn (w x y : Cx R) (h : cq K w = K.one) : ca K y (cm K (cc K w) (cm K (cm K w w) x)) = cm K w (ca K x (cm K (cc K w) y)) := by
  have l : ca K y (cm K (cc K w) (cm K (cm K w w) x)) = ca K y (rs K (cq K w) (cm K w x)) := by
    cases w
    cases x
    cases y
    apply cxe
    · dsimp only [cq, ca, cm, cc, rs]
      lib_ring
    · dsimp only [cq, ca, cm, cc, rs]
      lib_ring
  have r : cm K w (ca K x (cm K (cc K w) y)) = ca K (rs K (cq K w) y) (cm K w x) := by
    cases w
    cases x
    cases y
    apply cxe
    · dsimp only [cq, ca, cm, cc, rs]
      lib_ring
    · dsimp only [cq, ca, cm, cc, rs]
      lib_ring
  rw [l, r, h, rs_1, rs_1]

/-- **the shift** -/
theorem shift (h : Es K e) : ∀ j i, i < 2 ^ j → ∀ f : Nat → Cx R, (∀ n, f (n + 2 ^ j) = cm K (e 0 0) (f n)) →
    A K e j i (fun n => f (n + 1)) = cm K (e j i) (A K e j i f)
  | 0, i, hi, f, p => by
    have z : i = 0 := by
      cases i with
      | zero => rfl
      | succ i => exact absurd (Nat.lt_of_succ_lt_succ hi) (Nat.not_lt_zero i)
    rw [z]
    exact p 0
  | j + 1, i, hi, f, p => by
    obtain ⟨a, b, c⟩ := root K e h j i hi
    have q := shift h j (lw j i) a (fun n => f (n + n)) (fun n => by
      have x : n + 2 ^ j + (n + 2 ^ j) = n + n + 2 ^ (j + 1) := by
        rw [dbl]
        generalize 2 ^ j = m
        lib_nat
      show f (n + 2 ^ j + (n + 2 ^ j)) = _
      rw [x]
      exact p (n + n))
    have r : A K e j (lw j i) (fun n => f (n + n + 1 + 1)) = A K e j (lw j i) (fun n => f (n + 1 + (n + 1))) :=
      A_cg K e j _ _ _ (fun n => congrArg f (by lib_nat))
    show ca K (A K e j (lw j i) (fun n => f (n + n + 1))) (cm K (cc K (e (j + 1) i)) (A K e j (lw j i) (fun n => f (n + n + 1 + 1)))) =
      cm K (e (j + 1) i) (ca K (A K e j (lw j i) (fun n => f (n + n))) (cm K (cc K (e (j + 1) i)) (A K e j (lw j i) (fun n => f (n + n + 1)))))
    rw [r]
    have q' : A K e j (lw j i) (fun n => f (n + 1 + (n + 1))) = cm K (e j (lw j i)) (A K e j (lw j i) (fun n => f (n + n))) := q
    rw [q', ← b]
    exact turn K _ _ _ c

theorem lin_a (w x y x' y' c : Cx R) : ca K (ca K x (cm K c x')) (cm K (cc K w) (ca K y (cm K c y'))) =
    ca K (ca K x (cm K (cc K w) y)) (cm K c (ca K x' (cm K (cc K w) y'))) := by
  cases w
  cases x
  cases y
  cases x'
  cases y'
  cases c
  apply cxe
  · dsimp only [ca, cm, cc]
    lib_ring
  · dsimp only [ca, cm, cc]
    lib_ring

/-- **linear** -/
theorem lin (c : Cx R) : ∀ j i (f g : Nat → Cx R), A K e j i (fun n => ca K (f n) (cm K c (g n))) = ca K (A K e j i f) (cm K c (A K e j i g))
  | 0, _, _, _ => rfl
  | j + 1, i, f, g => by
    show ca K (A K e j (lw j i) (fun n => ca K (f (n + n)) (cm K c (g (n + n)))))
      (cm K (cc K (e (j + 1) i)) (A K e j (lw j i) (fun n => ca K (f (n + n + 1)) (cm K c (g (n + n + 1)))))) = _
    rw [lin c j (lw j i) (fun n => f (n + n)) (fun n => g (n + n)), lin c j (lw j i) (fun n => f (n + n + 1)) (fun n => g (n + n + 1))]
    exact lin_a K _ _ _ _ _ c

end TwFour
#print axioms TwFour.sn_cg
#print axioms TwFour.sn_ad
#print axioms TwFour.sn_pl
#print axioms TwFour.sn_eo
#print axioms TwFour.lw_lo
#print axioms TwFour.lw_hi
#print axioms TwFour.dbl
#print axioms TwFour.neg_sq
#print axioms TwFour.root
#print axioms TwFour.A_cg
#print axioms TwFour.two_sq
#print axioms TwFour.pars
#print axioms TwFour.rs_1
#print axioms TwFour.turn
#print axioms TwFour.shift
#print axioms TwFour.lin_a
#print axioms TwFour.lin
