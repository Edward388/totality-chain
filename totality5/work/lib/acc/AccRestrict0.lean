/-
  lib/acc/AccRestrict0.lean — T46 shared library, P vs NP cell 5' (round 560). Zero restriction of an XOR-of-MOD_3
  circuit (0/1 weights): if it computes the second count bit b2 of all n inputs, then with every input outside a set M
  fixed to 0 the same r gates, with supports cut down to M, compute b2 of the count inside M (restrict0).
    cnt_and, cntB_and, xsF_at, restrict0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCoefSystem
namespace LibAccRestrict0
set_option autoImplicit false
open LibAccDelta3 (T3)
open LibAccSubXor (ev cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccFacetCount (cntS)

theorem cnt_and (P M y : Nat → Bool) : ∀ n, cntS P (fun j => y j && M j) n = cntS (fun j => P j && M j) y n
  | 0 => rfl
  | n + 1 => by
    show cntS P (fun j => y j && M j) n + cond (P n && (y n && M n)) 1 0
      = cntS (fun j => P j && M j) y n + cond ((P n && M n) && y n) 1 0
    rw [cnt_and P M y n]
    cases P n <;> cases y n <;> cases M n <;> rfl

theorem cntB_and (M y : Nat → Bool) : ∀ n, cntB (fun j => y j && M j) n = cntS M y n
  | 0 => rfl
  | n + 1 => by
    show cntB (fun j => y j && M j) n + cond (y n && M n) 1 0 = cntS M y n + cond (M n && y n) 1 0
    rw [cntB_and M y n]
    cases y n <;> cases M n <;> rfl

theorem xsF_at (A B : Nat → (Nat → Bool) → Bool) (x x' : Nat → Bool) : ∀ r, (∀ g, g < r → A g x = B g x') →
    xsF A r x = xsF B r x'
  | 0, _ => rfl
  | r + 1, h => by
    show xor (xsF A r x) (A r x) = xor (xsF B r x') (B r x')
    rw [xsF_at A B x x' r (fun g hg => h g (Nat.lt_succ_of_lt hg)), h r (Nat.lt_succ_self r)]

/-- **Zero restriction outside M.** -/
theorem restrict0 (n r : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (M : Nat → Bool)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) r y = b2f (cntB y n)) (y : Nat → Bool) :
    xsF (fun g y => ev (t g) (cntS (fun j => S g j && M j) y n)) r y = b2f (cntS M y n) := by
  rw [← cntB_and M y n, ← hC (fun j => y j && M j)]
  exact xsF_at _ _ y _ r (fun g _ => by
    show ev (t g) (cntS (fun j => S g j && M j) y n) = ev (t g) (cntS (S g) (fun j => y j && M j) n)
    rw [cnt_and])

end LibAccRestrict0

#print axioms LibAccRestrict0.cnt_and
#print axioms LibAccRestrict0.cntB_and
#print axioms LibAccRestrict0.xsF_at
#print axioms LibAccRestrict0.restrict0
