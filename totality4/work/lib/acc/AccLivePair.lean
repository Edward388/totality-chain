/-
  lib/acc/AccLivePair.lean — T46 shared library, P vs NP cell 5' (round 565). Live-gate pair cover for XOR-of-MOD_3
  circuits (0/1 weights) computing b2: for every pair i != j of inputs and every assignment x, some gate g containing
  both i and j is live at x, i.e. ev t_g c != ev t_g (c + 2) where c is the count of x in S_g outside {i, j}
  (live_pair). A gate whose count is its switch-off residue (AccKillRes.killR) is never live (killed_not_live).
    xs_exists, it2_rot, live_pair, killed_not_live
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccKillRes
namespace LibAccLivePair
set_option autoImplicit false
open LibAccDelta3 (T3 it dl)
open LibAccSubXor (ev cntB)
open LibAccSubXor2 (rotN ev_shift)
open LibAccSubXorTop (xsF b2f)
open LibAccFacetCount (cntS)
open LibAccFacetList (allL Pm)

theorem xs_exists (A : Nat → (Nat → Bool) → Bool) (x : Nat → Bool) : ∀ r, xsF A r x = true → ∃ g, g < r ∧ A g x = true
  | 0, h => Bool.noConfusion h
  | r + 1, h => by
    have h' : xor (xsF A r x) (A r x) = true := h
    cases e : A r x
    · rw [e, Bool.xor_false] at h'
      obtain ⟨g, hg, hA⟩ := xs_exists A x r h'
      exact ⟨g, Nat.lt_succ_of_lt hg, hA⟩
    · exact ⟨r, Nat.lt_succ_self r, e⟩

theorem it2_rot (c : Nat) (t : T3) : (it 2 (rotN c t)).a = xor (ev t c) (ev t (c + 2)) := by
  rw [ev_shift c t 2, ← Nat.add_zero c, ev_shift c t 0, Nat.add_zero]
  generalize rotN c t = u
  cases u with
  | mk a b c => cases a <;> cases b <;> cases c <;> rfl

/-- **Some live gate covers every pair, at every assignment.** -/
theorem live_pair (n r : Nat) (S : Nat → Nat → Bool) (t : Nat → T3)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) r y = b2f (cntB y n))
    (i j : Nat) (hi : i < n) (hj : j < n) (hij : i ≠ j) (x : Nat → Bool) :
    ∃ g, g < r ∧ allL (S g) [i, j] = true ∧
      xor (ev (t g) (cntS (Pm [i, j] (S g)) x n)) (ev (t g) (cntS (Pm [i, j] (S g)) x n + 2)) = true := by
  obtain ⟨g, hg, hA⟩ := xs_exists _ x r (LibAccCoefSystem.coef_pair n r S t hC i j hi hj hij x)
  refine ⟨g, hg, ?_⟩
  revert hA
  cases e : allL (S g) [i, j]
  · intro hA; exact Bool.noConfusion hA
  · intro hA
    refine ⟨rfl, ?_⟩
    rw [← it2_rot]
    exact hA

/-- **A gate at its switch-off residue is not live.** -/
theorem killed_not_live (t : T3) (c : Nat) (h : ev t c = ev t (c + 2)) : xor (ev t c) (ev t (c + 2)) = false := by
  rw [h]; exact Bool.xor_self _

end LibAccLivePair

#print axioms LibAccLivePair.xs_exists
#print axioms LibAccLivePair.it2_rot
#print axioms LibAccLivePair.live_pair
#print axioms LibAccLivePair.killed_not_live
