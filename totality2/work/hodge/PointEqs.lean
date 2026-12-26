/-
  hodge/PointEqs.lean — HODGE cell HB-0: the equations of the point variety of a point p = (p_0 : ... : p_N) of
  projective space, given by coordinates that are complex Cauchy sequences: the 2x2 minors z_i p_j - z_j p_i for all
  pairs i, j < L (L = length of p), added to the equations eqs of X. Every minor is homogeneous of degree 1 and has
  Cauchy coefficients, so the second clause of AlgCycle5 holds for the point variety as soon as it holds for eqs.
    zerosN, unitE           exponent lists: all zero, and the unit exponent of z_i
    sum_zeros, sum_unit     their degrees 0 and 1 (i < L)
    nthC                    the i-th coordinate (zero past the end)
    minor, rowM, allM       the minors and the list of all of them
    ptEqs                   eqs followed by all minors
    mem_app                 membership in an append, by hand
    minor_ok, allM_ok       each minor: Cauchy coefficients and homogeneous of degree 1
    ptEqs_ok                the clause for ptEqs from the clause for eqs
  Lean 4 core plus hodge/CauchyFold. Proofs by hand.
-/
import hodge.CauchyFold

namespace PointEqs
open Open.HodgeF LibRat Open.RQ

/-- The exponent list of length L with all exponents 0. -/
def zerosN : Nat → List Nat
  | 0 => []
  | L + 1 => 0 :: zerosN L

/-- The exponent list of length L of the monomial z_i. -/
def unitE : Nat → Nat → List Nat
  | 0, _ => []
  | L + 1, 0 => 1 :: zerosN L
  | L + 1, i + 1 => 0 :: unitE L i

theorem fold_zeros (a : Nat) : ∀ L, (zerosN L).foldl (· + ·) a = a
  | 0 => rfl
  | L + 1 => fold_zeros a L

/-- **The monomial z_i has degree 1 when i < L.** -/
theorem sum_unit : ∀ L i, i < L → sumN (unitE L i) = 1
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | L + 1, 0, _ => fold_zeros 1 L
  | L + 1, i + 1, h => sum_unit L i (Nat.le_of_succ_le_succ h)

/-- The i-th coordinate, zero past the end. -/
def nthC : List CR → Nat → CR
  | [], _ => fun _ => gzero
  | c :: _, 0 => c
  | _ :: cs, i + 1 => nthC cs i

theorem cauchy_zero : CauchyC (fun _ => gzero) := P1OctPt.cauchy_cst gzero

/-- **Every coordinate of a point with Cauchy coordinates is Cauchy.** -/
theorem nth_cauchy : ∀ (p : List CR), (∀ c, c ∈ p → CauchyC c) → ∀ i, CauchyC (nthC p i)
  | [], _, _ => cauchy_zero
  | c :: _, h, 0 => h c (List.Mem.head _)
  | _ :: cs, h, i + 1 => nth_cauchy cs (fun c hc => h c (List.Mem.tail _ hc)) i

/-- The minor z_i p_j - z_j p_i of the point p. -/
def minor (p : List CR) (i j : Nat) : CPoly :=
  [(nthC p j, unitE p.length i), ((fun n => gneg (nthC p i n)), unitE p.length j)]

/-- The minors (i, j) for j < J. -/
def rowM (p : List CR) (i : Nat) : Nat → List CPoly
  | 0 => []
  | j + 1 => minor p i j :: rowM p i j

/-- The minors (i, j) for i < I and j < length p. -/
def allM (p : List CR) : Nat → List CPoly
  | 0 => []
  | i + 1 => rowM p i p.length ++ allM p i

/-- The equations of the point variety of p inside X = V(eqs). -/
def ptEqs (eqs : List CPoly) (p : List CR) : List CPoly := eqs ++ allM p p.length

/-- **Membership in an append.** -/
theorem mem_app {α : Type} {x : α} : ∀ {l1 l2 : List α}, x ∈ l1 ++ l2 → x ∈ l1 ∨ x ∈ l2
  | [], _, h => Or.inr h
  | _ :: _, _, List.Mem.head _ => Or.inl (List.Mem.head _)
  | _ :: _, _, List.Mem.tail _ h => (mem_app h).elim (fun h1 => Or.inl (List.Mem.tail _ h1)) Or.inr

/-- The clause of AlgCycle5 on one equation. -/
def EqOK (f : CPoly) : Prop := (∀ c, c ∈ f → CauchyC c.1) ∧ ∃ d, HomogC f d

/-- **Each minor has Cauchy coefficients and is homogeneous of degree 1.** -/
theorem minor_ok (p : List CR) (hp : ∀ c, c ∈ p → CauchyC c) (i j : Nat) (hi : i < p.length) (hj : j < p.length) :
    EqOK (minor p i j) := by
  refine ⟨fun c hc => ?_, 1, fun m hm => ?_⟩
  · cases hc with
    | head _ => exact nth_cauchy p hp j
    | tail _ h2 =>
      cases h2 with
      | head _ => exact CauchyOps.cauchy_gneg (nthC p i) (nth_cauchy p hp i)
      | tail _ h3 => exact nomatch h3
  · cases hm with
    | head _ => exact sum_unit p.length i hi
    | tail _ h2 =>
      cases h2 with
      | head _ => exact sum_unit p.length j hj
      | tail _ h3 => exact nomatch h3

theorem row_ok (p : List CR) (hp : ∀ c, c ∈ p → CauchyC c) (i : Nat) (hi : i < p.length) :
    ∀ J, J ≤ p.length → ∀ f, f ∈ rowM p i J → EqOK f
  | 0, _, _, h => nomatch h
  | J + 1, hJ, f, h => by
    cases h with
    | head _ => exact minor_ok p hp i J hi hJ
    | tail _ h2 => exact row_ok p hp i hi J (Nat.le_of_succ_le hJ) f h2

/-- **Every minor of the list is fine.** -/
theorem allM_ok (p : List CR) (hp : ∀ c, c ∈ p → CauchyC c) :
    ∀ I, I ≤ p.length → ∀ f, f ∈ allM p I → EqOK f
  | 0, _, _, h => nomatch h
  | I + 1, hI, f, h => (mem_app h).elim (fun h1 => row_ok p hp I hI p.length (Nat.le_refl _) f h1)
      (fun h2 => allM_ok p hp I (Nat.le_of_succ_le hI) f h2)

/-- **The second clause of AlgCycle5 for the point variety.** -/
theorem ptEqs_ok (eqs : List CPoly) (p : List CR) (he : ∀ f, f ∈ eqs → EqOK f) (hp : ∀ c, c ∈ p → CauchyC c) :
    ∀ f, f ∈ ptEqs eqs p → EqOK f := fun f h =>
  (mem_app h).elim (he f) (allM_ok p hp p.length (Nat.le_refl _) f)

/-- **The first clause: eqs is contained in ptEqs.** -/
theorem ptEqs_sub (eqs : List CPoly) (p : List CR) : ∀ f, f ∈ eqs → f ∈ ptEqs eqs p := fun _ h => by
  show _ ∈ eqs ++ _
  induction h with
  | head _ => exact List.Mem.head _
  | tail _ _ ih => exact List.Mem.tail _ ih

end PointEqs

#print axioms PointEqs.fold_zeros
#print axioms PointEqs.sum_unit
#print axioms PointEqs.cauchy_zero
#print axioms PointEqs.nth_cauchy
#print axioms PointEqs.mem_app
#print axioms PointEqs.minor_ok
#print axioms PointEqs.row_ok
#print axioms PointEqs.allM_ok
#print axioms PointEqs.ptEqs_ok
#print axioms PointEqs.ptEqs_sub
