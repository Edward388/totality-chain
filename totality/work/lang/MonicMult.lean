/-
  lang/MonicMult — a monic polynomial is not a zero divisor at the top modulo any element M, without forming a
  quotient ring (LGL P2d-0, T4, K7c, MG9d-3c-3h: the monic cofactor of a level factorization in the layer). Write
  Mlt M x when x = M c for some c. For G = g ++ [1] (degree r = g.length) and any list s:
      if every coefficient of s·G of index ≥ r is a multiple of M, then so is every coefficient of s   (monic_mlt)
  (the induction of lang/MonicUniq.monic_zero with "= 0" replaced by "multiple of M"). A list whose coefficients are
  multiples of M has products with every list (mul_mlt_l) and values at every point (ev_mlt) that are multiples
  of M.
    Mlt, mlt_zero, mlt_add, mlt_mul_r, mlt_neg, mlt_sub, mul_mlt_l, monic_mlt, ev_mlt
  Lean 4 core plus lang/NormCoprime; proofs by hand (lib_ring), no axioms.
-/
import lang.NormCoprime
import lib.RingTac

namespace MonicMult

open DetChain LibRing
open LibPoly (ev)
open Found.Mot57 (coef)
open Found.Mot58 (addR scal mulR coef_add coef_scal)

section
variable {R : Type} (K : CRing R)

/-- x is a multiple of M. -/
abbrev Mlt (M x : R) : Prop := Exists fun c : R => x = K.mul M c

theorem mlt_zero (M : R) : Mlt K M K.zero := ⟨K.zero, by lib_ring⟩

theorem mlt_add (M x y : R) (hx : Mlt K M x) (hy : Mlt K M y) : Mlt K M (K.add x y) :=
  match hx, hy with
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨K.add a b, by rw [ha, hb]; lib_ring⟩

theorem mlt_mul_r (M x y : R) (hx : Mlt K M x) : Mlt K M (K.mul x y) :=
  match hx with
  | ⟨a, ha⟩ => ⟨K.mul a y, by rw [ha]; lib_ring⟩

theorem mlt_mul_l (M x y : R) (hy : Mlt K M y) : Mlt K M (K.mul x y) :=
  match hy with
  | ⟨a, ha⟩ => ⟨K.mul x a, by rw [ha]; lib_ring⟩

theorem mlt_neg (M x : R) (hx : Mlt K M x) : Mlt K M (K.neg x) :=
  match hx with
  | ⟨a, ha⟩ => ⟨K.neg a, by rw [ha]; lib_ring⟩

/-- from x + y and y multiples, x is a multiple. -/
theorem mlt_sub (M x y : R) (hxy : Mlt K M (K.add x y)) (hy : Mlt K M y) : Mlt K M x :=
  match hxy, hy with
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨K.add a (K.neg b), by
      have e : x = K.add (K.add x y) (K.neg y) := by lib_ring
      rw [e, ha, hb]
      lib_ring⟩

/-- **coefficients multiples of M give a product with multiples of M as coefficients.** -/
theorem mul_mlt_l (M : R) (q : List R) : ∀ s : List R, (∀ k, Mlt K M (coef K s k)) →
    ∀ j, Mlt K M (coef K (mulR K s q) j)
  | [], _, j => by
    cases j with
    | zero => exact mlt_zero K M
    | succ j => exact mlt_zero K M
  | c :: s, h, j => by
    have ih := mul_mlt_l M q s (fun k => h (k + 1))
    rw [show mulR K (c :: s) q = addR K (scal K c q) (K.zero :: mulR K s q) from rfl, coef_add, coef_scal]
    refine mlt_add K M _ _ (mlt_mul_r K M c _ (h 0)) ?_
    cases j with
    | zero => exact mlt_zero K M
    | succ j => exact ih j

/-- **s · (g ++ [1]) a multiple of M in degrees ≥ deg G − 1 forces every coefficient of s to be one.** -/
theorem monic_mlt (M : R) (g : List R) : ∀ s : List R,
    (∀ i, g.length ≤ i → Mlt K M (coef K (mulR K s (g ++ [K.one])) i)) → ∀ i, Mlt K M (coef K s i)
  | [], _, i => by
    cases i with
    | zero => exact mlt_zero K M
    | succ i => exact mlt_zero K M
  | c :: s, h, i => by
    have h' : ∀ i, g.length ≤ i → Mlt K M (coef K (mulR K s (g ++ [K.one])) i) := fun i hi => by
      have e := h (i + 1) (Nat.le_succ_of_le hi)
      rw [show mulR K (c :: s) (g ++ [K.one]) = addR K (scal K c (g ++ [K.one])) (K.zero :: mulR K s (g ++ [K.one]))
        from rfl, coef_add, coef_scal, NormCoprime.coef_app_gt K K.one g (i + 1) (Nat.lt_succ_of_le hi)] at e
      have e2 : coef K (mulR K s (g ++ [K.one])) i
          = K.add (K.mul c K.zero) (coef K (K.zero :: mulR K s (g ++ [K.one])) (i + 1)) := by
        show _ = K.add (K.mul c K.zero) (coef K (mulR K s (g ++ [K.one])) i)
        lib_ring
      rw [e2]
      exact e
    have ih := monic_mlt M g s h'
    have hz : ∀ j, Mlt K M (coef K (mulR K s (g ++ [K.one])) j) := mul_mlt_l K M (g ++ [K.one]) s ih
    cases i with
    | succ i => exact ih i
    | zero =>
      show Mlt K M c
      have e := h g.length (Nat.le_refl _)
      rw [show mulR K (c :: s) (g ++ [K.one]) = addR K (scal K c (g ++ [K.one])) (K.zero :: mulR K s (g ++ [K.one]))
        from rfl, coef_add, coef_scal, NormCoprime.coef_app_len K K.one g] at e
      have hz2 : ∀ n, Mlt K M (coef K (K.zero :: mulR K s (g ++ [K.one])) n) := fun n => by
        cases n with
        | zero => exact mlt_zero K M
        | succ n => exact hz n
      have e3 : Mlt K M (K.mul c K.one) := mlt_sub K M _ _ e (hz2 g.length)
      have e4 : c = K.mul c K.one := by lib_ring
      rw [e4]
      exact e3

/-- **coefficients multiples of M give values multiples of M.** -/
theorem ev_mlt (M x : R) : ∀ p : List R, (∀ k, Mlt K M (coef K p k)) → Mlt K M (ev K p x)
  | [], _ => mlt_zero K M
  | _ :: p, h => mlt_add K M _ _ (h 0) (mlt_mul_l K M x _ (ev_mlt M x p (fun k => h (k + 1))))

end

end MonicMult

#print axioms MonicMult.Mlt
#print axioms MonicMult.mlt_zero
#print axioms MonicMult.mlt_add
#print axioms MonicMult.mlt_mul_r
#print axioms MonicMult.mlt_mul_l
#print axioms MonicMult.mlt_neg
#print axioms MonicMult.mlt_sub
#print axioms MonicMult.mul_mlt_l
#print axioms MonicMult.monic_mlt
#print axioms MonicMult.ev_mlt
