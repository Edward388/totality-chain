/-
  lib/acc/AccGatesOff.lean — T46 shared library, P vs NP cell 5' (round 609, Yu ladder Y7b). Switching off many MOD_3
  gates at once: for gates with input sets S_0, ..., S_m (0/1 weights), let u_g be the indicator vector of S_g over
  F_3. If the u_g are independent and every i-dimensional subspace of their span has support at least 4i - 2, then
  for any residues rho_g there is a 0/1 input x with |S_g cap x| = rho_g (mod 3) for all g (gates_res), and in
  particular one x at which every gate is at a switch-off point, kil (t_g) (cntS S_g x n) = false (gates_off).
    indF, lin_cnt, formsL, nth_formsL, len_formsL, gates_res, rot3, ev_add3, ev_addm, ev_md, gates_off
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccYuSol
import lib.acc.AccLiveSum
namespace LibAccGatesOff
set_option autoImplicit false
open DetChain
open LibMod (ZN znR)
open LibAccEch2 (Indep)
open LibAccMS (MS)
open LibAccTower (fld3)
open LibAccALMSol (linEv)
open LibAccYuSol (nthF yu_sol)
open LibAccFacetCount (cntS)
open LibAccDelta3 (T3)
open LibAccSubXor (ev rot)
open LibAccKillRes (killR killR_lt kill_exists)
open LibAccLiveSum (kil)

/-- Indicator vector of a set over F_3. -/
def indF (S : Nat → Bool) : Nat → ZN 2 := fun i => cond (S i) (znR 2).one (znR 2).zero

theorem lin_cnt (S p : Nat → Bool) : ∀ n, (linEv (znR 2) (indF S) p n).val = LibMod.md 3 (cntS S p n)
  | 0 => rfl
  | n + 1 => by
    have ih := lin_cnt S p n
    show LibMod.md 3 ((linEv (znR 2) (indF S) p n).val + (cond (p n) (indF S n) (znR 2).zero).val)
      = LibMod.md 3 (cntS S p n + cond (S n && p n) 1 0)
    rw [ih]
    show LibMod.md 3 (LibMod.md 3 (cntS S p n) + (cond (p n) (cond (S n) (znR 2).one (znR 2).zero) (znR 2).zero).val)
      = LibMod.md 3 (cntS S p n + cond (S n && p n) 1 0)
    cases p n <;> cases S n
    · exact LibMod.md_add_l (n := 3) (by decide) (cntS S p n) 0
    · exact LibMod.md_add_l (n := 3) (by decide) (cntS S p n) 0
    · exact LibMod.md_add_l (n := 3) (by decide) (cntS S p n) 0
    · exact LibMod.md_add_l (n := 3) (by decide) (cntS S p n) 1

/-- The indicator forms of S k, ..., S (k + B - 1). -/
def formsL (S : Nat → Nat → Bool) : Nat → Nat → List (Nat → ZN 2)
  | _, 0 => []
  | k, B + 1 => indF (S k) :: formsL S (k + 1) B

theorem nth_formsL (S : Nat → Nat → Bool) : ∀ B k j, j < B → nthF (znR 2) (formsL S k B) j = indF (S (k + j))
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | B + 1, k, 0, _ => rfl
  | B + 1, k, j + 1, h => by
    show nthF (znR 2) (formsL S (k + 1) B) j = indF (S (k + (j + 1)))
    rw [nth_formsL S B (k + 1) j (Nat.lt_of_succ_lt_succ h), Nat.succ_add_eq_add_succ]

theorem len_formsL (S : Nat → Nat → Bool) : ∀ B k, (formsL S k B).length = B
  | 0, _ => rfl
  | B + 1, k => congrArg (· + 1) (len_formsL S B (k + 1))

/-- **Any residues at once.** -/
theorem gates_res (N m : Nat) (S : Nat → Nat → Bool) (hi : Indep (znR 2) N (formsL S 0 (m + 1)))
    (hm : MS fld3 N (fun i => 4 * i - 2) (formsL S 0 (m + 1))) (rho : Nat → Nat) :
    ∃ x : Nat → Bool, ∀ g, g < m + 1 → LibMod.md 3 (cntS (S g) x N) = LibMod.md 3 (rho g) := by
  obtain ⟨x, hx⟩ := yu_sol N m _ (len_formsL S (m + 1) 0) hi hm (fun g => LibMod.mk 2 (rho g))
  refine ⟨x, fun g hg => ?_⟩
  have e := congrArg Subtype.val (hx g hg)
  rw [nth_formsL S (m + 1) 0 g hg, Nat.zero_add, lin_cnt] at e
  exact e

theorem rot3 (t : T3) : rot (rot (rot t)) = t := by
  cases t with
  | mk a b c => rfl

theorem ev_add3 (t : T3) (w : Nat) : ev t (w + 3) = ev t w := by
  show ev (rot (rot (rot t))) w = ev t w
  rw [rot3]

theorem ev_addm (t : T3) (w : Nat) : ∀ q, ev t (w + 3 * q) = ev t w
  | 0 => rfl
  | q + 1 => by
    show ev t (w + 3 * q + 3) = ev t w
    rw [ev_add3, ev_addm t w q]

theorem ev_md (t : T3) (c d : Nat) : ev t (c + d) = ev t (LibMod.md 3 c + d) := by
  have key : ∀ q r, c = 3 * q + r → c + d = (r + d) + 3 * q := by
    intro q r h; rw [h]; lib_nat
  rw [key _ _ (LibMod.spec 3 c), ev_addm]

/-- **All gates switched off at once.** -/
theorem gates_off (N m : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (hi : Indep (znR 2) N (formsL S 0 (m + 1)))
    (hm : MS fld3 N (fun i => 4 * i - 2) (formsL S 0 (m + 1))) :
    ∃ x : Nat → Bool, ∀ g, g < m + 1 → kil (t g) (cntS (S g) x N) = false := by
  obtain ⟨x, hx⟩ := gates_res N m S hi hm (fun g => killR (t g))
  refine ⟨x, fun g hg => ?_⟩
  have h1 : LibMod.md 3 (cntS (S g) x N) = killR (t g) :=
    (hx g hg).trans (LibMod.md_of_lt (by decide) (killR_lt (t g)))
  have a : ev (t g) (cntS (S g) x N) = ev (t g) (killR (t g)) := by
    have q := ev_md (t g) (cntS (S g) x N) 0; rw [h1] at q; exact q
  have b : ev (t g) (cntS (S g) x N + 2) = ev (t g) (killR (t g) + 2) := by
    have q := ev_md (t g) (cntS (S g) x N) 2; rw [h1] at q; exact q
  show xor (ev (t g) (cntS (S g) x N)) (ev (t g) (cntS (S g) x N + 2)) = false
  rw [a, b, ← kill_exists (t g)]
  cases ev (t g) (killR (t g)) <;> rfl

end LibAccGatesOff

#print axioms LibAccGatesOff.indF
#print axioms LibAccGatesOff.lin_cnt
#print axioms LibAccGatesOff.formsL
#print axioms LibAccGatesOff.nth_formsL
#print axioms LibAccGatesOff.len_formsL
#print axioms LibAccGatesOff.gates_res
#print axioms LibAccGatesOff.rot3
#print axioms LibAccGatesOff.ev_add3
#print axioms LibAccGatesOff.ev_addm
#print axioms LibAccGatesOff.ev_md
#print axioms LibAccGatesOff.gates_off
