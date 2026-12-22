/-
  lib/acc/AccAndCount.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 127: the AND/OR-gate count
  acO (MOD, negation and oracle gates free; the multiplicative-complexity measure of the GF(2)-linear-map route).
  Parity costs nothing in it (ac_par), and a restriction raises it by at most the number of leaves (ac_subst; the
  constants are empty AND/OR gates). Its known lower bounds for explicit functions are linear (round 127, wall W32).
    acO, acOL, ac_par, ac_lit, ac_subst, ac_substL
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccModFlip

namespace LibAccAndCount
open LibAccMagLocal LibAccMagDnf2 LibAccParLin LibAccSig3OF

mutual
def acO : OF → Nat
  | .var _ => 0
  | .neg f => acO f
  | .andG l => acOL l + 1
  | .orG l => acOL l + 1
  | .modG _ l => acOL l
  | .orc l => acOL l
def acOL : OFL → Nat
  | .nil => 0
  | .cons f l => acO f + acOL l
end

theorem ac_vl : ∀ n, acOL (vl n) = 0
  | 0 => rfl
  | n + 1 => by
    show 0 + acOL (vl n) = 0
    rw [ac_vl n]

/-- **Parity is free.** -/
theorem ac_par (n : Nat) : acO (.modG 2 (vl n)) = 0 := ac_vl n

theorem ac_lit (s : Bool ⊕ Nat) : acO (litOF s) ≤ 1 := by
  match s with
  | .inl true => exact Nat.le_refl 1
  | .inl false => exact Nat.le_refl 1
  | .inr _ => exact Nat.zero_le 1

mutual
theorem ac_subst (ρ : Nat → Bool ⊕ Nat) : ∀ g : OF, acO (subst ρ g) ≤ acO g + lvO g
  | .var j => ac_lit (ρ j)
  | .neg f => ac_subst ρ f
  | .andG l => by
    show acOL (substL ρ l) + 1 ≤ acOL l + 1 + lvOL l
    have h := ac_substL ρ l
    have e : acOL l + 1 + lvOL l = acOL l + lvOL l + 1 := by
      generalize acOL l = p
      generalize lvOL l = q
      lib_nat
    rw [e]
    exact Nat.succ_le_succ h
  | .orG l => by
    show acOL (substL ρ l) + 1 ≤ acOL l + 1 + lvOL l
    have h := ac_substL ρ l
    have e : acOL l + 1 + lvOL l = acOL l + lvOL l + 1 := by
      generalize acOL l = p
      generalize lvOL l = q
      lib_nat
    rw [e]
    exact Nat.succ_le_succ h
  | .modG _ l => ac_substL ρ l
  | .orc l => ac_substL ρ l
theorem ac_substL (ρ : Nat → Bool ⊕ Nat) : ∀ l : OFL, acOL (substL ρ l) ≤ acOL l + lvOL l
  | .nil => Nat.le_refl 0
  | .cons f l => by
    show acO (subst ρ f) + acOL (substL ρ l) ≤ acO f + acOL l + (lvO f + lvOL l)
    have e : acO f + acOL l + (lvO f + lvOL l) = (acO f + lvO f) + (acOL l + lvOL l) := by
      generalize acO f = a
      generalize acOL l = b
      generalize lvO f = c
      generalize lvOL l = d
      lib_nat
    rw [e]
    exact Nat.add_le_add (ac_subst ρ f) (ac_substL ρ l)
end

end LibAccAndCount

#print axioms LibAccAndCount.ac_vl
#print axioms LibAccAndCount.ac_par
#print axioms LibAccAndCount.ac_lit
#print axioms LibAccAndCount.ac_subst
#print axioms LibAccAndCount.ac_substL
