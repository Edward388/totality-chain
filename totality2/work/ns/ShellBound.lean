/-
  ns/ShellBound — G859c2-s6g-sum: for nonnegative terms, each dyadic shell sum is bounded by the total,
    Σ_{i < 2^j} f (2^j + i) ≤ Σ_{i < 2^J} f i      (j < J),
  over any cone (ordered ring). With ShellSplit this is the shell form of a band budget: a budget for the whole band
  |k| < 2^J bounds every shell budget by the same constant.

    le_add_nn   x ≤ y, z ≥ 0 ⇒ x ≤ y + z
    term_le     g ≥ 0, j < J ⇒ g j ≤ Σ_{i<J} g i
    shell_le    the bound above

  Lean 4 core only, proofs by hand, no axioms.
-/
import ns.ShellSplit

namespace ShellBound
open DetChain NSChain LibRing ShellSplit

variable {R : Type} (K : CRing R)

theorem le_add_nn (P : Cone K) (x y z : R) (h : Le K P x y) (hz : P.nn z) : Le K P x (K.add y z) :=
  match h with
  | ⟨d, hd, e⟩ => ⟨K.add d z, P.nn_add d z hd hz, by
      rw [← e]
      generalize x = a
      generalize d = b
      generalize z = c
      lib_ring⟩

theorem term_le (P : Cone K) (g : Nat → R) (hg : ∀ i, P.nn (g i)) (j : Nat) :
    ∀ J, j < J → Le K P (g j) (sumN K g J)
  | 0, h => absurd h (Nat.not_lt_zero j)
  | J + 1, h =>
    match Nat.lt_or_ge j J with
    | Or.inl hl => le_add_nn K P _ _ _ (term_le P g hg j J hl) (hg J)
    | Or.inr hge =>
      have e : j = J := Nat.le_antisymm (Nat.le_of_lt_succ h) hge
      ⟨sumN K g J, sumN_nn K P g hg J, by
        rw [e]
        show K.add (g J) (sumN K g J) = K.add (sumN K g J) (g J)
        generalize g J = a
        generalize sumN K g J = b
        lib_ring⟩

/-- **Each shell is bounded by the total.** -/
theorem shell_le (P : Cone K) (f : Nat → R) (hf : ∀ i, P.nn (f i)) (j J : Nat) (hj : j < J) :
    Le K P (sumN K (fun i => f (2 ^ j + i)) (2 ^ j)) (sumN K f (2 ^ J)) := by
  rw [shell_split K f J]
  have h1 : Le K P (sumN K (fun i => f (2 ^ j + i)) (2 ^ j))
      (sumN K (fun j => sumN K (fun i => f (2 ^ j + i)) (2 ^ j)) J) :=
    term_le K P (fun j => sumN K (fun i => f (2 ^ j + i)) (2 ^ j))
    (fun j => sumN_nn K P _ (fun i => hf (2 ^ j + i)) (2 ^ j)) j J hj
  match h1 with
  | ⟨d, hd, e⟩ =>
    exact ⟨K.add d (f 0), P.nn_add d (f 0) hd (hf 0), by
      rw [← e]
      generalize sumN K (fun i => f (2 ^ j + i)) (2 ^ j) = a
      generalize d = b
      generalize f 0 = c
      lib_ring⟩

end ShellBound

#print axioms ShellBound.le_add_nn
#print axioms ShellBound.term_le
#print axioms ShellBound.shell_le
