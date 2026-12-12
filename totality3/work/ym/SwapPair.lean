/-
  ym/SwapPair — T45C-g7d step 2c: the block map of a list of link exchanges.  On v = d·B + r (r < B) the renaming
  swV ps of SwapVal acts by the composed transpositions on the block number d; a block that no pair touches is
  fixed, and in ps = l₁ ++ (a, b) :: l₂ with l₁, l₂ avoiding a and b the block a goes to b and b to a.
    tauL           composed transpositions of the block numbers
    swV_dec        swV ps (d·B + r) = tauL ps d · B + r
    tauL_app       tauL (l₁ ++ l₂) = tauL l₁ ∘ tauL l₂
    tauL_out       no pair touches c ⇒ tauL ps c = c
    tauL_pair_a    tauL (l₁ ++ (a, b) :: l₂) a = b
    tauL_pair_b    tauL (l₁ ++ (a, b) :: l₂) b = a
    pair_split     end points without repetition ⇒ every pair (a, b) splits the list as l₁ ++ (a, b) :: l₂, a ≠ b
  Lean 4 core only, no axioms.
-/
import ym.SwapVal

namespace SwapPair

open SwapBlk SwapVal

/-- the composed transpositions of a list of pairs -/
def tauL : List (Nat × Nat) → Nat → Nat
  | [], d => d
  | p :: ps, d => tau p.1 p.2 (tauL ps d)

/-- **the renaming of a list of exchanges on the block decomposition** -/
theorem swV_dec (B r : Nat) (hr : r < B) : ∀ ps : List (Nat × Nat), (∀ p, p ∈ ps → p.1 ≠ p.2) →
    ∀ d, swV B ps (d * B + r) = tauL ps d * B + r
  | [], _, _ => rfl
  | p :: ps, hps, d => by
    show sw B p.1 p.2 (swV B ps (d * B + r)) = tau p.1 p.2 (tauL ps d) * B + r
    rw [swV_dec B r hr ps (fun q hq => hps q (List.Mem.tail _ hq)) d]
    exact sw_dec B p.1 p.2 (tauL ps d) r (hps p (List.Mem.head _)) hr

theorem tauL_app : ∀ (l₁ l₂ : List (Nat × Nat)) (d : Nat), tauL (l₁ ++ l₂) d = tauL l₁ (tauL l₂ d)
  | [], _, _ => rfl
  | p :: l₁, l₂, d => by
    show tau p.1 p.2 (tauL (l₁ ++ l₂) d) = tau p.1 p.2 (tauL l₁ (tauL l₂ d))
    rw [tauL_app l₁ l₂ d]

/-- **a block that no pair touches is fixed** -/
theorem tauL_out (c : Nat) : ∀ ps : List (Nat × Nat), (∀ p, p ∈ ps → p.1 ≠ c ∧ p.2 ≠ c) → tauL ps c = c
  | [], _ => rfl
  | p :: ps, h => by
    show tau p.1 p.2 (tauL ps c) = c
    rw [tauL_out c ps (fun q hq => h q (List.Mem.tail _ hq))]
    have hp := h p (List.Mem.head _)
    exact tau_id p.1 p.2 c hp.1 hp.2

/-- **the pair (a, b) sends the block a to b** -/
theorem tauL_pair_a (a b : Nat) (hab : a ≠ b) (l₁ l₂ : List (Nat × Nat))
    (h₁ : ∀ p, p ∈ l₁ → (p.1 ≠ a ∧ p.2 ≠ a) ∧ (p.1 ≠ b ∧ p.2 ≠ b))
    (h₂ : ∀ p, p ∈ l₂ → (p.1 ≠ a ∧ p.2 ≠ a) ∧ (p.1 ≠ b ∧ p.2 ≠ b)) :
    tauL (l₁ ++ (a, b) :: l₂) a = b := by
  rw [tauL_app]
  show tauL l₁ (tau a b (tauL l₂ a)) = b
  rw [tauL_out a l₂ (fun p hp => (h₂ p hp).1), tau_a]
  exact tauL_out b l₁ (fun p hp => (h₁ p hp).2)

/-- **the pair (a, b) sends the block b to a** -/
theorem tauL_pair_b (a b : Nat) (hab : a ≠ b) (l₁ l₂ : List (Nat × Nat))
    (h₁ : ∀ p, p ∈ l₁ → (p.1 ≠ a ∧ p.2 ≠ a) ∧ (p.1 ≠ b ∧ p.2 ≠ b))
    (h₂ : ∀ p, p ∈ l₂ → (p.1 ≠ a ∧ p.2 ≠ a) ∧ (p.1 ≠ b ∧ p.2 ≠ b)) :
    tauL (l₁ ++ (a, b) :: l₂) b = a := by
  rw [tauL_app]
  show tauL l₁ (tau a b (tauL l₂ b)) = a
  rw [tauL_out b l₂ (fun p hp => (h₂ p hp).2), tau_b a b hab]
  exact tauL_out a l₁ (fun p hp => (h₁ p hp).1)

/-! ## pairs with distinct end points -/

/-- the end points of the pairs -/
def ends : List (Nat × Nat) → List Nat
  | [] => []
  | p :: ps => p.1 :: p.2 :: ends ps

/-- no repetition -/
def ndp : List Nat → Prop
  | [] => True
  | x :: l => ¬ x ∈ l ∧ ndp l

theorem mem_ends1 (p : Nat × Nat) : ∀ ps : List (Nat × Nat), p ∈ ps → p.1 ∈ ends ps
  | [], h => nomatch h
  | q :: ps, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (List.Mem.tail _ (mem_ends1 p ps h'))

theorem mem_ends2 (p : Nat × Nat) : ∀ ps : List (Nat × Nat), p ∈ ps → p.2 ∈ ends ps
  | [], h => nomatch h
  | q :: ps, h => by
    cases h with
    | head => exact List.Mem.tail _ (List.Mem.head _)
    | tail _ h' => exact List.Mem.tail _ (List.Mem.tail _ (mem_ends2 p ps h'))

theorem ne_of_nmem {x y : Nat} {l : List Nat} (hx : ¬ x ∈ l) (hy : y ∈ l) : x ≠ y := fun e => hx (e ▸ hy)

/-- **a pair of a list with distinct end points splits the list, the rest avoiding its end points** -/
theorem pair_split (a b : Nat) : ∀ ps : List (Nat × Nat), (a, b) ∈ ps → ndp (ends ps) →
    a ≠ b ∧ ∃ l₁ l₂, ps = l₁ ++ (a, b) :: l₂ ∧
      (∀ p, p ∈ l₁ → (p.1 ≠ a ∧ p.2 ≠ a) ∧ (p.1 ≠ b ∧ p.2 ≠ b)) ∧
      (∀ p, p ∈ l₂ → (p.1 ≠ a ∧ p.2 ≠ a) ∧ (p.1 ≠ b ∧ p.2 ≠ b))
  | [], h, _ => nomatch h
  | q :: ps, h, hn => by
    have hn' : (¬ q.1 ∈ q.2 :: ends ps ∧ (¬ q.2 ∈ ends ps ∧ ndp (ends ps))) := hn
    obtain ⟨n1, n2, n3⟩ := hn'
    have n1' : ¬ q.1 ∈ ends ps := fun hm => n1 (List.Mem.tail _ hm)
    cases h with
    | head =>
      refine ⟨ne_of_nmem n1 (List.Mem.head _), [], ps, rfl, (fun p hp => nomatch hp), fun p hp => ?_⟩
      have m1 := mem_ends1 p ps hp
      have m2 := mem_ends2 p ps hp
      exact ⟨⟨(ne_of_nmem n1' m1).symm, (ne_of_nmem n1' m2).symm⟩,
        ⟨(ne_of_nmem n2 m1).symm, (ne_of_nmem n2 m2).symm⟩⟩
    | tail _ h' =>
      obtain ⟨hab, l₁, l₂, e, h₁, h₂⟩ := pair_split a b ps h' n3
      have ma : a ∈ ends ps := mem_ends1 (a, b) ps h'
      have mb : b ∈ ends ps := mem_ends2 (a, b) ps h'
      refine ⟨hab, q :: l₁, l₂, by rw [e]; rfl, fun p hp => ?_, h₂⟩
      cases hp with
      | head => exact ⟨⟨ne_of_nmem n1' ma, ne_of_nmem n2 ma⟩, ⟨ne_of_nmem n1' mb, ne_of_nmem n2 mb⟩⟩
      | tail _ hp' => exact h₁ p hp'

end SwapPair

#print axioms SwapPair.swV_dec
#print axioms SwapPair.tauL_app
#print axioms SwapPair.tauL_out
#print axioms SwapPair.tauL_pair_a
#print axioms SwapPair.tauL_pair_b
#print axioms SwapPair.mem_ends1
#print axioms SwapPair.mem_ends2
#print axioms SwapPair.ne_of_nmem
#print axioms SwapPair.pair_split
