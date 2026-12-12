/-
  ns/GoodRun.lean — T37 (goal G859c2-s3e): good steps recur for any nonnegative sequence with bounded partial sums,
  and the window chain over such starts. With Y = Q (the quantity whose bound at a window start gives the enstrophy
  bound on the window, ns/WindowZAt) this isolates the remaining hypothesis of the large-data chain as a bound on
  Σ_t Q_t (its Z part is the dissipation bound of CFLGlobal; the A part, Σ h·A_t, is the main problem).
    good_run        Σ_{t<m} Y_t ≤ S for all m and L·b > S  ⇒  every stretch of L steps has a step with Y ≤ b
    good_next_y     after every step m some m' ∈ (m, m + L] has Y_{m'} ≤ b
    good_chain_y    the chain of ns/GoodChain with goodness Y ≤ b
  Lean 4 core plus ns/GoodStep, ns/GoodChain.
-/
import ns.GoodStep
import ns.GoodChain

namespace GoodRun
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGronwall BadCount BadRun

section Ring
variable {R : Type} (K : CRing R) (O : OrdR K)

/-- **A good step in every stretch of L steps.** -/
theorem good_run (Y : Nat → R) (hY : ∀ s, O.nn (Y s)) (S b : R) (hS : ∀ m, Le K O.toCone (sumN K Y m) S)
    (L : Nat) (hL : ¬ Le K O.toCone (K.mul (castN K L) b) S) (s : Nat) :
    ∃ t, t < L ∧ Le K O.toCone (Y (s + t)) b := by
  cases GoodStep.split_run K O (fun t => Y (s + t)) b L with
  | inl h => exact h
  | inr h =>
    exact absurd (le_trans' K O.toCone _ _ _ (run_sum K O.toCone Y b hY s L h) (hS (s + L))) hL

theorem good_next_y (Y : Nat → R) (hY : ∀ s, O.nn (Y s)) (S b : R) (hS : ∀ m, Le K O.toCone (sumN K Y m) S)
    (L : Nat) (hL : ¬ Le K O.toCone (K.mul (castN K L) b) S) (m : Nat) :
    ∃ m', m < m' ∧ m' ≤ m + L ∧ Le K O.toCone (Y m') b := by
  obtain ⟨t, ht, hb⟩ := good_run K O Y hY S b hS L hL (m + 1)
  refine ⟨m + 1 + t, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_add_right (m + 1) t), ?_, hb⟩
  have e : m + 1 + t = m + (t + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 t]
  rw [e]
  exact Nat.add_le_add_left (Nat.succ_le_of_lt ht) m

/-- **The window chain over starts with Y ≤ b.** -/
theorem good_chain_y (Y : Nat → R) (hY : ∀ s, O.nn (Y s)) (S b : R) (hS : ∀ m, Le K O.toCone (sumN K Y m) S)
    (L : Nat) (hL : ¬ Le K O.toCone (K.mul (castN K L) b) S)
    (d : Nat → R) (c σ : R) (hc : O.nn c)
    (hwin : ∀ m m', m < m' → m' ≤ m + L → Le K O.toCone (Y m) b → Le K O.toCone (Y m') b →
      Le K O.toCone (d m') (K.add (K.mul c (d m)) σ))
    (m0 : Nat) (g0 : Le K O.toCone (Y m0) b) :
    ∀ K' : Nat, ∃ s, m0 + K' ≤ s ∧ s ≤ m0 + K' * L ∧ Le K O.toCone (Y s) b ∧
      Le K O.toCone (d s) (K.add (K.mul (pwr K c K') (d m0)) (K.mul σ (sumN K (pwr K c) K'))) :=
  GoodChain.good_chain K O (fun m => Le K O.toCone (Y m) b) d c σ L hc (fun m gm => by
    obtain ⟨m', h1, h2, g'⟩ := good_next_y K O Y hY S b hS L hL m
    exact ⟨m', h1, h2, g', hwin m m' h1 h2 gm g'⟩) m0 g0

end Ring

end GoodRun

#print axioms GoodRun.good_run
#print axioms GoodRun.good_next_y
#print axioms GoodRun.good_chain_y
