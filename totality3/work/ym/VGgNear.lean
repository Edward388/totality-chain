/-
  ym/VGgNear — T45, G78m 6f-A′-2c: the box moments gg of VBoxRec are Near the full theta moments (the hypothesis hG of VLrConc.conc).
  Box L = p + 5 + r, n = 2p or 2p + 1, reference window N = 2r + 1; the moment of index n + j (2 ≤ j ≤ 9) sits at the window N + d, d ≤ 8:
    ev29      a property of 2, …, 9 holds for every 2 ≤ j ≤ 9
    cEj, cOj  the sixteen parity cases (VGgSplit at the right window)
    near_all  **Near(ρ_n; j ↦ gg(L, n + j); V_N, A_N, η) for 2 ≤ j ≤ 9**, 20η = w²A_N,
              given the theta bounds of VThEv at the windows N, …, N + 8, 3 ≤ A_N²x, 20000τ_N ≤ w⁴ and (n + j)²w² ≤ 6
  Lean 4 core only, no axioms.
-/
import ym.VGgForm
import ym.VLrConc

namespace VGgNear

open YMChain LinkIntegral SU2Char VTh4x ThetaBound3 VBoxRec VGgForm

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem ev29 (P : Nat → Prop) (a2 : P 2) (a3 : P 3) (a4 : P 4) (a5 : P 5) (a6 : P 6) (a7 : P 7) (a8 : P 8) (a9 : P 9) :
    ∀ j, 2 ≤ j → j ≤ 9 → P j
  | 0, h, _ => absurd h (by decide)
  | 1, h, _ => absurd h (by decide)
  | 2, _, _ => a2
  | 3, _, _ => a3
  | 4, _, _ => a4
  | 5, _, _ => a5
  | 6, _, _ => a6
  | 7, _, _ => a7
  | 8, _, _ => a8
  | 9, _, _ => a9
  | j + 10, _, h => absurd h (by
      intro h'
      exact Nat.not_succ_le_zero j (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
        (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h'))))))))))

/-- the moment of index n + j is a parity form at the window 2r + 1 + d, d ≤ 8 -/
def PP (Q : R) (L n r j : Nat) : Prop :=
  ∃ d, d ≤ 8 ∧ (gg K Q L (n + j) = Ev K Q (2 * r + 1 + d) (n + j) ∨ gg K Q L (n + j) = Od K Q (2 * r + 1 + d) (n + j))

theorem cE2 (Q : R) (p r : Nat) : PP K Q (p + 5 + r) (2 * p) r 2 := by
  have e := VGgSplit.gg_even2 K Q (p + 1) (4 + r)
  rw [show p + 1 + (4 + r) = p + 5 + r by lib_nat, show 2 * (4 + r) + 1 = 2 * r + 1 + 8 by lib_nat,
    show 2 * (p + 1) = 2 * p + 2 by lib_nat] at e
  exact ⟨8, by decide, Or.inl e⟩

theorem cE3 (Q : R) (p r : Nat) : PP K Q (p + 5 + r) (2 * p) r 3 := by
  have e := VGgSplit.gg_odd2 K Q (p + 1) (3 + r)
  rw [show p + 1 + 1 + (3 + r) = p + 5 + r by lib_nat, show 2 * (3 + r) + 1 = 2 * r + 1 + 6 by lib_nat,
    show 2 * (p + 1) + 1 = 2 * p + 3 by lib_nat] at e
  exact ⟨6, by decide, Or.inr e⟩

theorem cE4 (Q : R) (p r : Nat) : PP K Q (p + 5 + r) (2 * p) r 4 := by
  have e := VGgSplit.gg_even2 K Q (p + 2) (3 + r)
  rw [show p + 2 + (3 + r) = p + 5 + r by lib_nat, show 2 * (3 + r) + 1 = 2 * r + 1 + 6 by lib_nat,
    show 2 * (p + 2) = 2 * p + 4 by lib_nat] at e
  exact ⟨6, by decide, Or.inl e⟩

theorem cE5 (Q : R) (p r : Nat) : PP K Q (p + 5 + r) (2 * p) r 5 := by
  have e := VGgSplit.gg_odd2 K Q (p + 2) (2 + r)
  rw [show p + 2 + 1 + (2 + r) = p + 5 + r by lib_nat, show 2 * (2 + r) + 1 = 2 * r + 1 + 4 by lib_nat,
    show 2 * (p + 2) + 1 = 2 * p + 5 by lib_nat] at e
  exact ⟨4, by decide, Or.inr e⟩

theorem cE6 (Q : R) (p r : Nat) : PP K Q (p + 5 + r) (2 * p) r 6 := by
  have e := VGgSplit.gg_even2 K Q (p + 3) (2 + r)
  rw [show p + 3 + (2 + r) = p + 5 + r by lib_nat, show 2 * (2 + r) + 1 = 2 * r + 1 + 4 by lib_nat,
    show 2 * (p + 3) = 2 * p + 6 by lib_nat] at e
  exact ⟨4, by decide, Or.inl e⟩

theorem cE7 (Q : R) (p r : Nat) : PP K Q (p + 5 + r) (2 * p) r 7 := by
  have e := VGgSplit.gg_odd2 K Q (p + 3) (1 + r)
  rw [show p + 3 + 1 + (1 + r) = p + 5 + r by lib_nat, show 2 * (1 + r) + 1 = 2 * r + 1 + 2 by lib_nat,
    show 2 * (p + 3) + 1 = 2 * p + 7 by lib_nat] at e
  exact ⟨2, by decide, Or.inr e⟩

theorem cE8 (Q : R) (p r : Nat) : PP K Q (p + 5 + r) (2 * p) r 8 := by
  have e := VGgSplit.gg_even2 K Q (p + 4) (1 + r)
  rw [show p + 4 + (1 + r) = p + 5 + r by lib_nat, show 2 * (1 + r) + 1 = 2 * r + 1 + 2 by lib_nat,
    show 2 * (p + 4) = 2 * p + 8 by lib_nat] at e
  exact ⟨2, by decide, Or.inl e⟩

theorem cE9 (Q : R) (p r : Nat) : PP K Q (p + 5 + r) (2 * p) r 9 := by
  have e := VGgSplit.gg_odd2 K Q (p + 4) (0 + r)
  rw [show p + 4 + 1 + (0 + r) = p + 5 + r by lib_nat, show 2 * (0 + r) + 1 = 2 * r + 1 + 0 by lib_nat,
    show 2 * (p + 4) + 1 = 2 * p + 9 by lib_nat] at e
  exact ⟨0, by decide, Or.inr e⟩

theorem cO2 (Q : R) (p r : Nat) : PP K Q (p + 5 + r) (2 * p + 1) r 2 := by
  have e := VGgSplit.gg_odd2 K Q (p + 1) (3 + r)
  rw [show p + 1 + 1 + (3 + r) = p + 5 + r by lib_nat, show 2 * (3 + r) + 1 = 2 * r + 1 + 6 by lib_nat,
    show 2 * (p + 1) + 1 = 2 * p + 1 + 2 by lib_nat] at e
  exact ⟨6, by decide, Or.inr e⟩

theorem cO3 (Q : R) (p r : Nat) : PP K Q (p + 5 + r) (2 * p + 1) r 3 := by
  have e := VGgSplit.gg_even2 K Q (p + 2) (3 + r)
  rw [show p + 2 + (3 + r) = p + 5 + r by lib_nat, show 2 * (3 + r) + 1 = 2 * r + 1 + 6 by lib_nat,
    show 2 * (p + 2) = 2 * p + 1 + 3 by lib_nat] at e
  exact ⟨6, by decide, Or.inl e⟩

theorem cO4 (Q : R) (p r : Nat) : PP K Q (p + 5 + r) (2 * p + 1) r 4 := by
  have e := VGgSplit.gg_odd2 K Q (p + 2) (2 + r)
  rw [show p + 2 + 1 + (2 + r) = p + 5 + r by lib_nat, show 2 * (2 + r) + 1 = 2 * r + 1 + 4 by lib_nat,
    show 2 * (p + 2) + 1 = 2 * p + 1 + 4 by lib_nat] at e
  exact ⟨4, by decide, Or.inr e⟩

theorem cO5 (Q : R) (p r : Nat) : PP K Q (p + 5 + r) (2 * p + 1) r 5 := by
  have e := VGgSplit.gg_even2 K Q (p + 3) (2 + r)
  rw [show p + 3 + (2 + r) = p + 5 + r by lib_nat, show 2 * (2 + r) + 1 = 2 * r + 1 + 4 by lib_nat,
    show 2 * (p + 3) = 2 * p + 1 + 5 by lib_nat] at e
  exact ⟨4, by decide, Or.inl e⟩

theorem cO6 (Q : R) (p r : Nat) : PP K Q (p + 5 + r) (2 * p + 1) r 6 := by
  have e := VGgSplit.gg_odd2 K Q (p + 3) (1 + r)
  rw [show p + 3 + 1 + (1 + r) = p + 5 + r by lib_nat, show 2 * (1 + r) + 1 = 2 * r + 1 + 2 by lib_nat,
    show 2 * (p + 3) + 1 = 2 * p + 1 + 6 by lib_nat] at e
  exact ⟨2, by decide, Or.inr e⟩

theorem cO7 (Q : R) (p r : Nat) : PP K Q (p + 5 + r) (2 * p + 1) r 7 := by
  have e := VGgSplit.gg_even2 K Q (p + 4) (1 + r)
  rw [show p + 4 + (1 + r) = p + 5 + r by lib_nat, show 2 * (1 + r) + 1 = 2 * r + 1 + 2 by lib_nat,
    show 2 * (p + 4) = 2 * p + 1 + 7 by lib_nat] at e
  exact ⟨2, by decide, Or.inl e⟩

theorem cO8 (Q : R) (p r : Nat) : PP K Q (p + 5 + r) (2 * p + 1) r 8 := by
  have e := VGgSplit.gg_odd2 K Q (p + 4) (0 + r)
  rw [show p + 4 + 1 + (0 + r) = p + 5 + r by lib_nat, show 2 * (0 + r) + 1 = 2 * r + 1 + 0 by lib_nat,
    show 2 * (p + 4) + 1 = 2 * p + 1 + 8 by lib_nat] at e
  exact ⟨0, by decide, Or.inr e⟩

theorem cO9 (Q : R) (p r : Nat) : PP K Q (p + 5 + r) (2 * p + 1) r 9 := by
  have e := VGgSplit.gg_even2 K Q (p + 5) (0 + r)
  rw [show p + 5 + (0 + r) = p + 5 + r by lib_nat, show 2 * (0 + r) + 1 = 2 * r + 1 + 0 by lib_nat,
    show 2 * (p + 5) = 2 * p + 1 + 9 by lib_nat] at e
  exact ⟨0, by decide, Or.inl e⟩

theorem pp_all (Q : R) (p r : Nat) (n : Nat) (hn : n = 2 * p ∨ n = 2 * p + 1) : ∀ j, 2 ≤ j → j ≤ 9 → PP K Q (p + 5 + r) n r j := by
  cases hn with
  | inl h => subst h; exact ev29 _ (cE2 K Q p r) (cE3 K Q p r) (cE4 K Q p r) (cE5 K Q p r) (cE6 K Q p r) (cE7 K Q p r) (cE8 K Q p r) (cE9 K Q p r)
  | inr h => subst h; exact ev29 _ (cO2 K Q p r) (cO3 K Q p r) (cO4 K Q p r) (cO5 K Q p r) (cO6 K Q p r) (cO7 K Q p r) (cO8 K Q p r) (cO9 K Q p r)

theorem near_all (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q w η : R) (p r n : Nat) (hn : n = 2 * p ∨ n = 2 * p + 1)
    (hQ : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (hx0 : O.le K.zero (K.add K.one (K.neg (K.mul Q Q)))) (hxw : O.le (K.add K.one (K.neg (K.mul Q Q))) w)
    (hx10 : O.le (K.mul (cN K 10) (K.add K.one (K.neg (K.mul Q Q)))) K.one) (hw1 : O.le w K.one)
    (hwp : YMChain.Pos K O w) (hA : YMChain.Pos K O (th3 K Q (2 * r + 1))) (hA1 : O.le K.one (th3 K Q (2 * r + 1)))
    (h3 : O.le (cN K 3) (K.mul (K.mul (th3 K Q (2 * r + 1)) (th3 K Q (2 * r + 1))) (K.add K.one (K.neg (K.mul Q Q)))))
    (hT : ∀ d, d ≤ 8 → B K O (K.mul (cN K 3) (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))))
          (K.mul (cN K 4) (K.mul (th3 K Q (2 * r + 1 + d)) (AltDiff.tS K (VThEv.g2 K Q) (2 * r + 1 + d)))))
    (ht : ∀ d, d ≤ 8 → B K O (K.mul (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q))))
            (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))))
          (K.mul (cN K 729) (K.mul (th3 K Q (2 * r + 1 + d)) (th4 K Q (2 * r + 1 + d)))))
    (hm : ∀ j, j ≤ 9 → O.le (K.mul (cN K ((n + j) * (n + j))) (K.mul w w)) (cN K 6))
    (hτ : O.le (K.mul (cN K 20000) (VGgTail.tau K Q (2 * r + 1))) (K.mul (K.mul w w) (K.mul w w)))
    (hη : K.mul (cN K 20) η = K.mul (K.mul w w) (th3 K Q (2 * r + 1))) :
    ∀ j, 2 ≤ j → j ≤ 9 → VSosP.Near K O (VLrConc.rh K w n) (fun j => gg K Q (p + 5 + r) (n + j))
      (AltDiff.tU K (VThEv.g2 K Q) (2 * r + 1)) (th3 K Q (2 * r + 1)) η j := by
  intro j h2 h9
  obtain ⟨d, hd, hor⟩ := pp_all K Q p r n hn j h2 h9
  have hd16 : d ≤ 16 := Nat.le_trans hd (by decide)
  have fb := form_both K O h1 h10 Q w (2 * r + 1) d (n + j) hQ hQ1 hx0 hxw hx10 hw1 hwp hA hA1 h3 hd16 (hT d hd) (ht d hd) (hm j h9) hτ
  rw [← hη] at fb
  cases hor with
  | inl e => exact near_of K O h1 h10 _ _ _ _ _ n j rfl fb.1 _ e
  | inr e => exact near_of K O h1 h10 _ _ _ _ _ n j rfl fb.2 _ e

#print axioms VGgNear.ev29
#print axioms VGgNear.cE2
#print axioms VGgNear.cO9
#print axioms VGgNear.pp_all
#print axioms VGgNear.near_all

end VGgNear
