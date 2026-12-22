/-
  lib/acc/AccTwistSym.lean — T46 shared library, P vs NP cell 5' (round 71): why the shared-variable direct sum
  (round 64 twist_ds) needs a separation hypothesis. tw g ps x is the AND of g over the variable maps in ps. If every
  map fixes g (g symmetric under them), the twisted AND is g itself (tw_sym), so no principle of the form
  "L(tw g ps) ≥ |ps|·L(g)/c" can hold without a hypothesis that the copies g∘π differ; with copies equal in pairs it
  collapses to the distinct ones (tw_dup). The statement left open is therefore twist_ds for maps whose copies are
  pairwise distinct (and, by AccTwistCap, at b ≥ (2+δ) log n variables).
    tw, tw_sym, tw_dup
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccTwistSym

/-- the AND of g over the variable maps ps. -/
def tw (g : (Nat → Bool) → Bool) : List (Nat → Nat) → (Nat → Bool) → Bool
  | [], _ => true
  | p :: ps, x => g (fun j => x (p j)) && tw g ps x

/-- **Symmetric copies collapse.** If every map fixes g, the twisted AND over a nonempty list is g. -/
theorem tw_sym (g : (Nat → Bool) → Bool) (p : Nat → Nat) (ps : List (Nat → Nat))
    (h : ∀ q, q ∈ p :: ps → ∀ x, g (fun j => x (q j)) = g x) (x : Nat → Bool) : tw g (p :: ps) x = g x := by
  show (g (fun j => x (p j)) && tw g ps x) = g x
  rw [h p (List.Mem.head _) x]
  induction ps with
  | nil => cases g x <;> rfl
  | cons q qs ih =>
    show (g x && (g (fun j => x (q j)) && tw g qs x)) = g x
    rw [h q (List.Mem.tail _ (List.Mem.head _)) x]
    have ih' := ih (fun r hr => h r (match hr with
      | List.Mem.head _ => List.Mem.head _
      | List.Mem.tail _ hm => List.Mem.tail _ (List.Mem.tail _ hm)))
    cases hg : g x with
    | false => rfl
    | true =>
      rw [hg] at ih'
      show tw g qs x = true
      cases ht : tw g qs x with
      | true => rfl
      | false => rw [ht] at ih'; exact ih'

/-- **Duplicate copies collapse.** Repeating a map does not change the twisted AND. -/
theorem tw_dup (g : (Nat → Bool) → Bool) (p : Nat → Nat) (ps : List (Nat → Nat)) (x : Nat → Bool) :
    tw g (p :: p :: ps) x = tw g (p :: ps) x := by
  show (g (fun j => x (p j)) && (g (fun j => x (p j)) && tw g ps x)) = (g (fun j => x (p j)) && tw g ps x)
  cases g (fun j => x (p j)) <;> rfl

end LibAccTwistSym

#print axioms LibAccTwistSym.tw_sym
#print axioms LibAccTwistSym.tw_dup
