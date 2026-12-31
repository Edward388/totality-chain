/-
  T185 (Fagin: NP = ESO), part 9. found/Fg9 — quantifying over whole
  tuples of variables: a list of values pushed in front of a valuation
  (the last pushed value is variable 0); first-order definable bounded
  ∀ and ∃ over d-tuples; reading the pushed tuple back.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Fg8

namespace Found

namespace Fg

open Gt

/-- push the values ws in front of v (the last one becomes variable 0) -/
def extW (v : Nat → Nat) : List Nat → Nat → Nat
  | [] => v
  | x :: ws => extW (consV v x) ws

theorem extW_off (v : Nat → Nat) : (ws : List Nat) → ∀ k, extW v ws (k + lenG ws) = v k
  | [], _ => rfl
  | x :: ws, k => by
    show extW (consV v x) ws (k + (lenG ws + 1)) = v k
    rw [← Nat.add_assoc, Nat.add_right_comm k (lenG ws) 1]
    show extW (consV v x) ws ((k + 1) + lenG ws) = v k
    rw [extW_off (consV v x) ws (k + 1)]
    rfl

theorem extW_range (v : Nat → Nat) : (ws : List Nat) → lmapG (extW v ws) (rangeG (lenG ws)) = ws
  | [] => rfl
  | x :: ws => by
    show extW (consV v x) ws (lenG ws) :: lmapG (extW (consV v x) ws) (rangeG (lenG ws)) = x :: ws
    have h0 := extW_off (consV v x) ws 0
    rw [Nat.zero_add] at h0
    rw [h0, extW_range (consV v x) ws]
    rfl

theorem extW_congr {v w : Nat → Nat} (h : ∀ k, v k = w k) : (ws : List Nat) → ∀ k, extW v ws k = extW w ws k
  | [], k => h k
  | x :: ws, k => extW_congr (v := consV v x) (w := consV w x) (fun j => match j with
    | 0 => rfl
    | j + 1 => h j) ws k

/-- bounded ∀ over d-tuples -/
theorem defF_allT {P : FStr → (Nat → Nat) → Prop} :
    (d : Nat) → DefF P → DefF (fun A v => ∀ ws, lenG ws = d → DigitsLt A.n ws → P A (extW v ws))
  | 0, hP => defF_congr (fun A v => ⟨fun h ws hl _ => match ws, hl with
      | [], _ => h, fun h => h [] rfl trivial⟩) hP
  | d + 1, hP => by
    have ih := defF_allT d hP
    refine defF_congr (fun A v => ⟨fun h ws hl hd => ?_, fun h x hx ws hl hd => h (x :: ws) (congrArg (· + 1) hl) ⟨hx, hd⟩⟩) (defF_all ih)
    match ws, hl, hd with
    | x :: ws, hl, ⟨hx, hd⟩ => exact h x hx ws (Nat.succ.inj hl) hd

/-- bounded ∃ over d-tuples -/
theorem defF_exT {P : FStr → (Nat → Nat) → Prop} :
    (d : Nat) → DefF P → DefF (fun A v => ∃ ws, lenG ws = d ∧ DigitsLt A.n ws ∧ P A (extW v ws))
  | 0, hP => defF_congr (fun A v => ⟨fun h => ⟨[], rfl, trivial, h⟩, fun ⟨ws, hl, _, h⟩ => match ws, hl with
      | [], _ => h⟩) hP
  | d + 1, hP => by
    have ih := defF_exT d hP
    refine defF_congr (fun A v => ⟨fun ⟨x, hx, ws, hl, hd, h⟩ => ⟨x :: ws, congrArg (· + 1) hl, ⟨hx, hd⟩, h⟩,
      fun ⟨ws, hl, hd, h⟩ => ?_⟩) (defF_ex ih)
    match ws, hl, hd with
    | x :: ws, hl, ⟨hx, hd⟩ => exact ⟨x, hx, ws, Nat.succ.inj hl, hd, h⟩

end Fg

end Found

#print axioms Found.Fg.extW_range
#print axioms Found.Fg.defF_allT
#print axioms Found.Fg.defF_exT
#print axioms Found.Fg.extW_off
#print axioms Found.Fg.extW_congr
