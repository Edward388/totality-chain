/-
  hodge/Fermat6.lean — T41 cycle 22: the Hodge characters of X_6^n, every n.

  Lean 4 core plus hodge/FermatFull. For m = 6 the Hodge system has rank 1 (the rows t = 1, 5 are
  opposite), and its one equation reads 2·#1 + #2 = #4 + 2·#5 (#v = number of exponents equal to v).
  So a character is Hodge iff its count vector is symmetric (#v = #(6−v), the linear-subspace part)
  plus a multiple of the standard direction (1, −2, 0, 2, −1)… i.e. exactly the span found in
  NUMERIC_HODGE.txt (EXC = 0 for m = 6 once the standard shapes are added).
    extract_lin   S + u = S' + v coefficientwise and S·x = S'·x ⇒ u·x = v·x
    hodge6_rel    every Hodge character of X_6^n satisfies 2·#1 + #2 = #4 + 2·#5
-/
import hodge.FermatFull

namespace Fermat6
open FTAChain FrobChain FermatPrime FermatFull

theorem extract_lin (M : Nat) (s s' u v x : Nat → Nat)
    (hs : ∀ c, c < M → s c + u c = s' c + v c)
    (h : dot M s x = dot M s' x) : dot M u x = dot M v x := by
  have e1 : dot M s x + dot M u x = dot M s' x + dot M v x := by
    unfold dot
    rw [← sum_add, ← sum_add]
    exact sum_ext _ _ _ (fun c hc => by rw [← rdistrib, ← rdistrib, hs c hc])
  rw [h] at e1
  exact cancel_l e1

def u6 (c : Nat) : Nat := match c with
  | 3 => 2
  | 4 => 4
  | _ => 0
def v6 (c : Nat) : Nat := match c with
  | 0 => 4
  | 1 => 2
  | _ => 0

def cert6 : Bool :=
  allBelow (fun c =>
    Nat.beq (S1 (units 6) (fun t => pos (nthD [-1, 0, 0, 0, 0] (t - 1))) (fun t => negp (nthD [-1, 0, 0, 0, 0] (t - 1))) (qf 6) (rf 6) c + u6 c)
      (S1 (units 6) (fun t => pos (nthD [-1, 0, 0, 0, 0] (t - 1))) (fun t => negp (nthD [-1, 0, 0, 0, 0] (t - 1))) (rf 6) (qf 6) c + v6 c)) 5

theorem cert6_ok : cert6 = true := rfl

/-- **Hodge characters of X_6^n** satisfy 2·#1 + #2 = #4 + 2·#5. -/
theorem hodge6_rel (a : List Nat) (hin : AllIn 5 a) (h : HodgeList 6 a) :
    cnt 1 a + cnt 1 a + cnt 2 a = cnt 4 a + (cnt 5 a + cnt 5 a) := by
  let x : Nat → Nat := fun c => cnt (c + 1) a
  have hx : ∀ t, t ∈ units 6 → dot 5 (qf 6 t) x = dot 5 (rf 6 t) x := by
    intro t ht
    have e := h t ht
    rw [regroup 5 _ a hin, regroup 5 _ a hin] at e
    unfold dot
    rw [sum_ext _ _ _ (fun c _ => nmul_comm (qf 6 t c) (x c)),
      sum_ext _ _ _ (fun c _ => nmul_comm (rf 6 t c) (x c))]
    exact e
  have k := extract_lin 5 _ _ u6 v6 x (fun c hc => beq_eq (all_range _ 5 cert6_ok c hc))
    (combine1 5 (qf 6) (rf 6) x _ _ (units 6) hx)
  -- k : 2·x₃ + 4·x₄ = 4·x₀ + 2·x₁  (indices c = residue − 1)
  have k' : 2 * x 3 + 4 * x 4 = 4 * x 0 + 2 * x 1 := by
    have l : dot 5 u6 x = 2 * x 3 + 4 * x 4 := by
      show 0 + 0 * x 0 + 0 * x 1 + 0 * x 2 + 2 * x 3 + 4 * x 4 = _
      rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.zero_add]
    have r : dot 5 v6 x = 4 * x 0 + 2 * x 1 := by
      show 0 + 4 * x 0 + 2 * x 1 + 0 * x 2 + 0 * x 3 + 0 * x 4 = _
      rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.zero_add]; rfl
    rw [← l, ← r]; exact k
  -- divide by 2
  have f4 : ∀ y, 4 * y = 2 * y + 2 * y := fun y => nright_distrib 2 2 y
  have two : 2 * (x 3 + (x 4 + x 4)) = 2 * (x 0 + x 0 + x 1) := by
    rw [nleft_distrib, nleft_distrib, nleft_distrib, nleft_distrib, ← f4 (x 4), ← f4 (x 0)]
    exact k'
  exact (Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 1) two).symm

end Fermat6

#print axioms Fermat6.extract_lin
#print axioms Fermat6.cert6_ok
#print axioms Fermat6.hodge6_rel
