/-
  hodge/ComplBig.lean — T41 cycle 1432 (goal G824 — done): complementing a character in odd degree swaps the
  entries above and below m/2. For m = 2j + 3 and entries < m:
    big_append   #big(l₁ ++ l₂) = #big(l₁) + #big(l₂)
    compl_big    #big(m − c) + #big(c) = |c|
  (each x contributes one to exactly one side by PairBig.pair_big). With HalfBig.half_big this says that the complement
  m − c of a balanced character is again half above m/2.

  Lean 4 core plus hodge/PairBig.
-/
import hodge.PairBig

namespace ComplBig
open HalfBig

theorem big_append (m : Nat) : ∀ l₁ l₂ : List Nat, big m (l₁ ++ l₂) = big m l₁ + big m l₂
  | [], l₂ => (Nat.zero_add _).symm
  | a :: l₁, l₂ => by
    show (if Nat.ble m (2 * a) = true then 1 else 0) + big m (l₁ ++ l₂)
      = ((if Nat.ble m (2 * a) = true then 1 else 0) + big m l₁) + big m l₂
    rw [big_append m l₁ l₂, Nat.add_assoc]

def allLt (m : Nat) : List Nat → Prop
  | [] => True
  | x :: l => x < m ∧ allLt m l

theorem compl_big (j : Nat) : ∀ c : List Nat, allLt (2 * j + 3) c →
    big (2 * j + 3) (c.map (fun x => 2 * j + 3 - x)) + big (2 * j + 3) c = c.length
  | [], _ => rfl
  | x :: c, ⟨hx, hc⟩ => by
    have p := PairBig.pair_big j x hx
    have ih := compl_big j c hc
    show ((if Nat.ble (2 * j + 3) (2 * (2 * j + 3 - x)) = true then 1 else 0)
        + big (2 * j + 3) (c.map (fun x => 2 * j + 3 - x)))
      + ((if Nat.ble (2 * j + 3) (2 * x) = true then 1 else 0) + big (2 * j + 3) c) = c.length + 1
    have p' : (if Nat.ble (2 * j + 3) (2 * x) = true then 1 else 0)
        + ((if Nat.ble (2 * j + 3) (2 * (2 * j + 3 - x)) = true then 1 else 0) + 0) = 1 := p
    generalize (if Nat.ble (2 * j + 3) (2 * x) = true then 1 else 0) = A at p' ⊢
    generalize (if Nat.ble (2 * j + 3) (2 * (2 * j + 3 - x)) = true then 1 else 0) = B at p' ⊢
    generalize big (2 * j + 3) (c.map (fun x => 2 * j + 3 - x)) = M at ih ⊢
    generalize big (2 * j + 3) c = C at ih ⊢
    rw [show B + M + (A + C) = (M + C) + (A + (B + 0)) by lib_nat, ih, p']

end ComplBig

#print axioms ComplBig.big_append
#print axioms ComplBig.compl_big
