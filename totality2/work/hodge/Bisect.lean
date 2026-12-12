/-
  hodge/Bisect.lean — HODGE goal HC-T1c-e2 (onto, lower half): rational bisection for a Boolean test p on Q.
  From an interval (lo, hi) with p lo = false and p hi = true, k halving steps keep the sign pattern and divide
  the width by 2^k:
    mid_id, step_inv, bis_inv     the pattern p lo = false, p hi = true is kept
    step_width, bis_width         2^k · (hi_k − lo_k) = hi − lo
    bis_nn                        0 ≤ hi − lo ⇒ 0 ≤ hi_k − lo_k
  Used with p r = [f(r) ≥ target] for the monotone lower-chart modulus f of hodge/OctRad.
  Lean 4 core plus hodge/P1OctBox. Proofs by hand.
-/
import hodge.P1OctBox

namespace Bisect
open Open.HodgeF LibRat Open.RQ P1OctBox

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- One half. -/
def c2 : Q := normQ 1 2 (Nat.succ_le_succ (Nat.zero_le 1))

theorem two_c2 : M (A ratR.one ratR.one) c2 = ratR.one := rfl

theorem c2_nn : ratPos.nn c2 := ⟨1, rfl⟩

def mid (lo hi : Q) : Q := M c2 (A lo hi)

def step (p : Q → Bool) (iv : Q × Q) : Q × Q :=
  match p (mid iv.1 iv.2) with
  | true => (iv.1, mid iv.1 iv.2)
  | false => (mid iv.1 iv.2, iv.2)

def bis (p : Q → Bool) : Nat → Q × Q → Q × Q
  | 0, iv => iv
  | k + 1, iv => bis p k (step p iv)

def pw : Nat → Q
  | 0 => ratR.one
  | k + 1 => M (A ratR.one ratR.one) (pw k)

def wid (iv : Q × Q) : Q := A iv.2 (N iv.1)

theorem step_inv (p : Q → Bool) (iv : Q × Q) (h0 : p iv.1 = false) (h1 : p iv.2 = true) :
    p (step p iv).1 = false ∧ p (step p iv).2 = true := by
  unfold step
  cases hm : p (mid iv.1 iv.2) with
  | true => exact ⟨h0, hm⟩
  | false => exact ⟨hm, h1⟩

theorem bis_inv (p : Q → Bool) : ∀ (k : Nat) (iv : Q × Q), p iv.1 = false → p iv.2 = true →
    p (bis p k iv).1 = false ∧ p (bis p k iv).2 = true
  | 0, _, h0, h1 => ⟨h0, h1⟩
  | k + 1, iv, h0, h1 => by
    have s := step_inv p iv h0 h1
    exact bis_inv p k (step p iv) s.1 s.2

theorem lo_id (a b c : Q) (h : M (A ratR.one ratR.one) c = ratR.one) :
    M (A ratR.one ratR.one) (A (M c (A a b)) (N a)) = A b (N a) := by
  have e : M (A ratR.one ratR.one) (A (M c (A a b)) (N a)) = A (M (M (A ratR.one ratR.one) c) (A a b)) (N (A a a)) := by
    lib_ring
  rw [e, h]
  lib_ring

theorem hi_id (a b c : Q) (h : M (A ratR.one ratR.one) c = ratR.one) :
    M (A ratR.one ratR.one) (A b (N (M c (A a b)))) = A b (N a) := by
  have e : M (A ratR.one ratR.one) (A b (N (M c (A a b)))) = A (A b b) (N (M (M (A ratR.one ratR.one) c) (A a b))) := by
    lib_ring
  rw [e, h]
  lib_ring

theorem step_width (p : Q → Bool) (iv : Q × Q) : M (A ratR.one ratR.one) (wid (step p iv)) = wid iv := by
  unfold step
  cases p (mid iv.1 iv.2) with
  | true => exact lo_id iv.1 iv.2 c2 two_c2
  | false => exact hi_id iv.1 iv.2 c2 two_c2

theorem pw_succ (k : Nat) (x : Q) : M (pw (k + 1)) x = M (pw k) (M (A ratR.one ratR.one) x) := by
  show M (M (A ratR.one ratR.one) (pw k)) x = _
  generalize pw k = P
  lib_ring

/-- 2^k · (hi_k − lo_k) = hi − lo. -/
theorem bis_width (p : Q → Bool) : ∀ (k : Nat) (iv : Q × Q), M (pw k) (wid (bis p k iv)) = wid iv
  | 0, iv => by
    show M ratR.one (wid iv) = wid iv
    generalize wid iv = w
    lib_ring
  | k + 1, iv => by
    show M (pw (k + 1)) (wid (bis p k (step p iv))) = wid iv
    rw [pw_succ]
    have i := bis_width p k (step p iv)
    have w2 := step_width p iv
    have e2 : M (pw k) (M (A ratR.one ratR.one) (wid (bis p k (step p iv))))
        = M (A ratR.one ratR.one) (M (pw k) (wid (bis p k (step p iv)))) := by
      generalize pw k = P
      generalize wid (bis p k (step p iv)) = W
      lib_ring
    rw [e2, i, w2]

theorem step_nn (p : Q → Bool) (iv : Q × Q) (h : ratPos.nn (wid iv)) : ratPos.nn (wid (step p iv)) := by
  have e : wid (step p iv) = M c2 (M (A ratR.one ratR.one) (wid (step p iv))) := by
    have e1 : M c2 (M (A ratR.one ratR.one) (wid (step p iv))) = M (M (A ratR.one ratR.one) c2) (wid (step p iv)) := by
      generalize wid (step p iv) = W
      lib_ring
    rw [e1, two_c2]
    generalize wid (step p iv) = W
    lib_ring
  rw [e, step_width]
  exact ratPos.nn_mul _ _ c2_nn h

theorem bis_nn (p : Q → Bool) : ∀ (k : Nat) (iv : Q × Q), ratPos.nn (wid iv) → ratPos.nn (wid (bis p k iv))
  | 0, _, h => h
  | k + 1, iv, h => bis_nn p k (step p iv) (step_nn p iv h)

end Bisect

#print axioms Bisect.two_c2
#print axioms Bisect.c2_nn
#print axioms Bisect.step_inv
#print axioms Bisect.bis_inv
#print axioms Bisect.lo_id
#print axioms Bisect.hi_id
#print axioms Bisect.step_width
#print axioms Bisect.pw_succ
#print axioms Bisect.bis_width
#print axioms Bisect.step_nn
#print axioms Bisect.bis_nn
