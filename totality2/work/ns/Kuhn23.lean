/-
  ns/Kuhn23.lean — T37 goal NS-CN1c-3 (Sperner's lemma, constructive): for every Sperner labelling ℓ of the grid
  {0, …, c+1}^m (ns/Kuhn18.Sperner) the number of doors fixed by the switch sw (fully labelled Kuhn simplices) is
  odd, so a fully labelled simplex exists: induction on m with ns/Kuhn11.door_parity (boundary doors ≡ fully
  labelled doors mod 2) and ns/Kuhn22.count_eq (boundary doors = fully labelled simplices of the top face).
    ss, two_mul', rearr, odd_of     parity arithmetic by hand
    base                            m = 0: one configuration, fixed
    odd_full                        the count is odd
    sperner                         a valid configuration that is a door fixed by sw, and all labels 0, …, m occur
  Lean 4 core plus ns/Kuhn22. Proofs by hand.
-/
import ns.Kuhn22

namespace Kuhn23
open InvPar Kuhn3 Kuhn4 Kuhn5 Kuhn6 Kuhn7 Kuhn8 Kuhn9 Kuhn10 Kuhn11 Kuhn13 Kuhn18 Kuhn22

theorem ss (p q : Nat) : p + 1 + (q + 1) = p + q + 1 + 1 := congrArg Nat.succ (add_succ_comm p q)

theorem two_mul' : ∀ a : Nat, 2 * a = a + a
  | 0 => rfl
  | a + 1 => by
    show 2 * a + 2 = a + 1 + (a + 1)
    rw [ss a a, two_mul' a]

theorem rearr (k : Nat) : ∀ a : Nat, k + k + 1 + (a + a) = k + a + (k + a) + 1
  | 0 => rfl
  | a + 1 => by
    have e1 : k + k + 1 + (a + 1 + (a + 1)) = k + k + 1 + (a + a) + 1 + 1 :=
      congrArg (fun t => k + k + 1 + t) (ss a a)
    have e2 : k + (a + 1) + (k + (a + 1)) + 1 = k + a + (k + a) + 1 + 1 + 1 := by
      show k + a + 1 + (k + a + 1) + 1 = _
      rw [ss (k + a) (k + a)]
    rw [e1, e2, rearr k a]

/-- **x + 2d odd ⇒ x odd.** -/
theorem odd_of : ∀ (d x w : Nat), x + (d + d) = w + w + 1 → ∃ k, x = k + k + 1
  | 0, _, w, h => ⟨w, h⟩
  | d + 1, x, w, h => by
    have h' : x + (d + d + 1 + 1) = w + w + 1 := by
      rw [← ss d d]
      exact h
    cases w with
    | zero => exact Nat.noConfusion (Nat.succ.inj h')
    | succ w =>
      have h2 : x + (d + d) + 1 + 1 = w + w + 1 + 1 + 1 := by
        rw [← ss w w]
        exact h'
      exact odd_of d x w (Nat.succ.inj (Nat.succ.inj h2))

/-- **One configuration in dimension 0, fixed by the switch.** -/
theorem base (dec : DecidableEq Cfg) (c : Nat) (ℓ : List Nat → Nat) :
    fixC dec (sw ℓ) (doors (c + 1) 0 ℓ) = 0 + 0 + 1 := by
  have hd0 : doors (c + 1) 0 ℓ = [([], [], 0)] := rfl
  rw [hd0]
  show 0 + fb dec (sw ℓ) ([], [], 0) = 0 + 0 + 1
  have hi : idxA (atN [ℓ []] 0) [ℓ []] 0 = [0] := by
    show (match Nat.beq (ℓ []) (ℓ []) with
      | true => 0 :: idxA (ℓ []) [] (0 + 1)
      | false => idxA (ℓ []) [] (0 + 1)) = [0]
    rw [beq_self]
    all_goals rfl
  have hs : sw ℓ ([], [], 0) = ([], [], 0) := by
    show ([], [], findOther [ℓ []] 0) = ([], [], 0)
    rw [Kuhn12.one_key [ℓ []] 0 [0] hi rfl]
  rw [fb_fix dec (sw ℓ) _ hs]
  all_goals rfl

/-- **The number of fully labelled simplices is odd.** -/
theorem odd_full (dec : DecidableEq Cfg) (c : Nat) :
    ∀ (m : Nat) (ℓ : List Nat → Nat), Sperner (c + 1) m ℓ → ∃ k, fixC dec (sw ℓ) (doors (c + 1) m ℓ) = k + k + 1
  | 0, ℓ, _ => ⟨0, base dec c ℓ⟩
  | m + 1, ℓ, hS => by
    obtain ⟨k, hk⟩ := odd_full dec c m (fun v => ℓ (v ++ [c + 1])) (face_sperner (c + 1) m ℓ hS)
    obtain ⟨a, d, hp⟩ := door_parity dec (c + 1) (m + 1) (Nat.succ_pos c) ℓ
    rw [count_eq dec c m ℓ hS, hk, two_mul', two_mul', rearr k a] at hp
    exact odd_of d _ (k + a) hp.symm

theorem len_pos {α : Type} : ∀ l : List α, (∃ k, l.length = k + k + 1) → ∃ y, y ∈ l
  | [], ⟨_, h⟩ => Nat.noConfusion h
  | y :: _, _ => ⟨y, List.Mem.head _⟩

/-- **Sperner's lemma on the Kuhn triangulation**: a fully labelled simplex exists. -/
theorem sperner (dec : DecidableEq Cfg) (c m : Nat) (ℓ : List Nat → Nat) (hS : Sperner (c + 1) m ℓ) :
    ∃ x, Valid (c + 1) m x ∧ isDoor m ℓ x ∧ sw ℓ x = x := by
  obtain ⟨k, hk⟩ := odd_full dec c m ℓ hS
  rw [fixC_filter] at hk
  obtain ⟨y, hy⟩ := len_pos _ ⟨k, hk⟩
  have h1 := mem_filter _ hy
  have h2 := mem_doors (c + 1) m (Nat.succ_pos c) ℓ y h1.1
  exact ⟨y, h2.1, h2.2, fixB_true dec _ y h1.2⟩

end Kuhn23

#print axioms Kuhn23.ss
#print axioms Kuhn23.two_mul'
#print axioms Kuhn23.rearr
#print axioms Kuhn23.odd_of
#print axioms Kuhn23.base
#print axioms Kuhn23.odd_full
#print axioms Kuhn23.len_pos
#print axioms Kuhn23.sperner
