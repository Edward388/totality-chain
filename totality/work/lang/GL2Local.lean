/-
  lang/GL2Local — T43, cycle 4 (GL2 over ℚ): the place/read split at one prime.

  Automorphic side at p: sequences a(p^n) obeying the Hecke recursion
      a(p^(n+2)) = t · a(p^(n+1)) − d · a(p^n),   a(1) = 1,  a(p) = t,     (d = p^(k−1) χ(p))
  Galois side at p: the characteristic data (t, d) = (tr, det) of ρ(Frob_p), with eigenvalues α, β.
    place (t, d)          = the sequence h t d  (h 0 = 1, h 1 = t, Hecke recursion)
    read  a               = (a(p), a(p)^2 − a(p^2))
    read_place            read (place (t, d)) = (t, d)                       (unit iso)
    fix_iff               a = place (read a)  ↔  a obeys the Hecke recursion  (counit iso on Fix)
    h_symm                with t = α + β, d = α β:  h t d n = Σ_{i ≤ n} α^i β^(n−i) = tr Sym^n ρ(Frob_p)
  So at each unramified p "Hecke eigenvalues a(p^n)" and "traces of Sym^n of Frobenius" are the same
  data, in every commutative ring. Checked exactly on Δ (τ(p^n), p ≤ 7) before the proof.

  Lean 4 core only, proofs by hand, no axioms.
-/
import DetChain
import lang.Frobenius

namespace GL2Local

open Frobenius

variable {R : Type} (K : DetChain.CRing R)

def sub (x y : R) : R := K.add x (K.neg y)

/-- `place (t, d)`: the Hecke-recursive sequence. -/
def h (t d : R) : Nat → R
  | 0 => K.one
  | 1 => t
  | n + 2 => sub K (K.mul t (h t d (n + 1))) (K.mul d (h t d n))

/-- `read a = (a 1, a 1 ^ 2 − a 2)`. -/
def readTD (a : Nat → R) : R × R := (a 1, sub K (K.mul (a 1) (a 1)) (a 2))

def Hecke (a : Nat → R) : Prop :=
  a 0 = K.one ∧ ∀ n, a (n + 2) = sub K (K.mul (a 1) (a (n + 1))) (K.mul (sub K (K.mul (a 1) (a 1)) (a 2)) (a n))

theorem sub_sub_self (x y : R) : sub K x (sub K x y) = y := by
  show K.add x (K.neg (K.add x (K.neg y))) = y
  have e : K.neg (K.add x (K.neg y)) = K.add (K.neg x) y := by
    apply (DetChain.neg_unique K _ _ _).symm
    rw [K.add_assoc, ← K.add_assoc y x (K.neg y), K.add_comm y x, K.add_assoc x y, K.add_neg y,
      DetChain.add_zero', DetChain.add_neg']
  rw [e, ← K.add_assoc, K.add_neg, K.zero_add]

theorem read_place (t d : R) : readTD K (h K t d) = (t, d) := by
  show (t, sub K (K.mul t t) (h K t d 2)) = (t, d)
  have h2 : h K t d 2 = sub K (K.mul t t) (K.mul d K.one) := rfl
  rw [h2, K.mul_comm d K.one, K.one_mul, sub_sub_self]

theorem place_hecke (t d : R) : Hecke K (h K t d) := by
  refine ⟨rfl, fun n => ?_⟩
  have e := congrArg Prod.snd (read_place K t d)
  show h K t d (n + 2) = sub K (K.mul t (h K t d (n + 1))) (K.mul (sub K (K.mul t t) (h K t d 2)) (h K t d n))
  have e' : sub K (K.mul t t) (h K t d 2) = d := e
  rw [e']
  rfl

theorem hecke_eq_place (a : Nat → R) (ha : Hecke K a) :
    ∀ n, a n = h K (readTD K a).1 (readTD K a).2 n
  | 0 => ha.1
  | 1 => rfl
  | n + 2 => by
    rw [ha.2 n, hecke_eq_place a ha (n + 1), hecke_eq_place a ha n]
    rfl

/-- **Counit iso on the fixed points**: `a` is `place (read a)` iff it obeys the Hecke recursion. -/
theorem fix_iff (a : Nat → R) : (∀ n, a n = h K (readTD K a).1 (readTD K a).2 n) ↔ Hecke K a := by
  constructor
  · intro hf
    have hp := place_hecke K (readTD K a).1 (readTD K a).2
    refine ⟨(hf 0).trans hp.1, fun n => ?_⟩
    rw [hf (n + 2), hf (n + 1), hf n, hp.2 n]
    have r := read_place K (readTD K a).1 (readTD K a).2
    have r1 : h K (readTD K a).1 (readTD K a).2 1 = (readTD K a).1 := rfl
    have r2 : sub K (K.mul (h K (readTD K a).1 (readTD K a).2 1) (h K (readTD K a).1 (readTD K a).2 1))
        (h K (readTD K a).1 (readTD K a).2 2) = (readTD K a).2 := congrArg Prod.snd r
    rw [r1] at r2 |-
    rw [r2]
    show sub K (K.mul (a 1) (h K (readTD K a).1 (readTD K a).2 (n + 1))) (K.mul (readTD K a).2 (h K (readTD K a).1 (readTD K a).2 n))
      = sub K (K.mul (a 1) (h K (readTD K a).1 (readTD K a).2 (n + 1))) (K.mul (sub K (K.mul (a 1) (a 1)) (a 2)) (h K (readTD K a).1 (readTD K a).2 n))
    rfl
  · exact hecke_eq_place K a

/-- `Σ_{i ≤ n} α^i β^(n−i)`, by `s (n+1) = α^(n+1) + β · s n`. -/
def symTr (α β : R) : Nat → R
  | 0 => K.one
  | n + 1 => K.add (pw K α (n + 1)) (K.mul β (symTr α β n))

/-- **Hecke eigenvalues are symmetric-power traces of Frobenius.** -/
theorem h_symm (α β : R) : ∀ n, h K (K.add α β) (K.mul α β) n = symTr K α β n
  | 0 => rfl
  | 1 => by
    show K.add α β = K.add (K.mul K.one α) (K.mul β K.one)
    rw [K.one_mul, K.mul_comm β K.one, K.one_mul]
  | n + 2 => by
    show sub K (K.mul (K.add α β) (h K (K.add α β) (K.mul α β) (n + 1)))
        (K.mul (K.mul α β) (h K (K.add α β) (K.mul α β) n))
      = K.add (pw K α (n + 2)) (K.mul β (symTr K α β (n + 1)))
    rw [h_symm α β (n + 1), h_symm α β n]
    -- α s(n+1) = α^(n+2) + αβ s(n)
    have e1 : K.mul α (symTr K α β (n + 1)) = K.add (pw K α (n + 2)) (K.mul (K.mul α β) (symTr K α β n)) := by
      show K.mul α (K.add (pw K α (n + 1)) (K.mul β (symTr K α β n))) = _
      rw [K.distrib, K.mul_comm α (pw K α (n + 1)), ← K.mul_assoc]
      rfl
    show K.add (K.mul (K.add α β) (symTr K α β (n + 1))) (K.neg (K.mul (K.mul α β) (symTr K α β n))) = _
    rw [DetChain.right_distrib, e1, K.add_assoc, K.add_assoc, K.add_comm (K.mul β (symTr K α β (n + 1))),
      ← K.add_assoc (K.mul (K.mul α β) (symTr K α β n)), K.add_neg, K.zero_add]

end GL2Local

#print axioms GL2Local.sub_sub_self
#print axioms GL2Local.read_place
#print axioms GL2Local.place_hecke
#print axioms GL2Local.hecke_eq_place
#print axioms GL2Local.fix_iff
#print axioms GL2Local.h_symm
