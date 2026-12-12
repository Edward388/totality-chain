/-
  T189 line. found/MAfail — the boundary of Martin's axiom: MA fails for
  continuum many dense sets.  For Cohen forcing (conditions (n, f): the first
  n bits of f; stronger = longer and agreeing), the dense sets
  D_n (length > n) and E_f (disagrees with f somewhere), indexed by
  ℕ ⊕ (ℕ → Bool), are met by no filter: the generic function would have to
  disagree with itself.  (MA_ℵ₀ holds: found/MartinAxiom.)  The bit read off
  the filter uses the choice of the classical point.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.ClassicalPoint

namespace Found

namespace MAF

open CP

/-- Cohen conditions: the first `n` bits of `f` -/
abbrev Cond := Nat × (Nat → Bool)

/-- q is stronger than p -/
def Le (q p : Cond) : Prop := p.1 ≤ q.1 ∧ ∀ i, i < p.1 → q.2 i = p.2 i

def Dn (n : Nat) (p : Cond) : Prop := n < p.1
def Ef (f : Nat → Bool) (p : Cond) : Prop := ∃ i, i < p.1 ∧ p.2 i ≠ f i

structure Filter' where
  G : Cond → Prop
  up : ∀ p q, G q → Le q p → G p
  dir : ∀ p q, G p → G q → ∃ r, G r ∧ Le r p ∧ Le r q

/-- no filter meets every D_n and every E_f -/
theorem ma_fails (K : Classical') (F : Filter') (hD : ∀ n, ∃ p, F.G p ∧ Dn n p)
    (hE : ∀ f, ∃ p, F.G p ∧ Ef f p) : False := by
  let g : Nat → Bool := fun n => (K.ch (fun p => F.G p ∧ Dn n p) (hD n)).2 n
  have hg : ∀ n, F.G (K.ch (fun p => F.G p ∧ Dn n p) (hD n)) ∧ Dn n (K.ch (fun p => F.G p ∧ Dn n p) (hD n)) :=
    fun n => K.ch_spec (fun p => F.G p ∧ Dn n p) (hD n)
  match hE g with
  | ⟨s, hs, i, hi, hne⟩ =>
    match F.dir s (K.ch (fun p => F.G p ∧ Dn i p) (hD i)) hs (hg i).1 with
    | ⟨r, _, hrs, hrt⟩ =>
      exact hne ((hrs.2 i hi).symm.trans (hrt.2 i (hg i).2))

end MAF

end Found

#print axioms Found.MAF.ma_fails
