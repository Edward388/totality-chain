/-
  lib/acc/AccMagDeg.lean — T46 shared library, P vs NP cell 5' (work/PNP_MAG.md, path 5 "deg_loc"): degree methods
  against oracle formulas. dgO K g is the degree bound a polynomial method assigns: an ordinary gate multiplies the
  children's degree by K (its approximating degree), an oracle gate of fan-in m by m (a function of m bits is a
  multilinear polynomial of degree ≤ m), a variable has degree 1. dpO is the depth counting every gate.
    dg_bound     fiO g ≤ l, 1 ≤ K  ⇒  dgO K g ≤ (max K l)^(dpO g)       (independent of the oracle)
    DegKill      the method: every oracle formula with degree bound ≤ D is wrong somewhere on L, whatever the oracle
    deg_loc      DegKill L K D and (max K l)^d ≤ D  ⇒  no oracle formula of depth ≤ d and fan-in ≤ l computes L
                 (degree methods localize while the oracle fan-in stays within the degree budget)
    deg_void     a target on its first n variables is never DegKill with D ≥ n (the target is a single oracle gate
                 of degree bound ≤ n): at oracle fan-in ℓ ≥ n^(1/d) the budget (max K ℓ)^d ≥ n makes the method void
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagLocW

namespace LibAccMagDeg
open Found.Pnp815 LibAccMagLocal LibAccMagLocW

mutual
def dgO (K : Nat) : OF → Nat
  | .var _ => 1
  | .neg f => dgO K f
  | .andG l => K * mdgO K l
  | .orG l => K * mdgO K l
  | .modG _ l => K * mdgO K l
  | .orc l => lenOL l * mdgO K l
def mdgO (K : Nat) : OFL → Nat
  | .nil => 0
  | .cons f l => Nat.max (dgO K f) (mdgO K l)
end

mutual
def dpO : OF → Nat
  | .var _ => 0
  | .neg f => dpO f
  | .andG l => dpOL l + 1
  | .orG l => dpOL l + 1
  | .modG _ l => dpOL l + 1
  | .orc l => dpOL l + 1
def dpOL : OFL → Nat
  | .nil => 0
  | .cons f l => Nat.max (dpO f) (dpOL l)
end

theorem le_max_l (a b : Nat) : a ≤ Nat.max a b := LibAccToLC.max_le_l a b
theorem le_max_r (a b : Nat) : b ≤ Nat.max a b := LibAccToLC.max_le_r a b

theorem pow_le_exp {B : Nat} (hB : 1 ≤ B) {a : Nat} : ∀ {b : Nat}, a ≤ b → B ^ a ≤ B ^ b
  | b, h => match Nat.le.dest h with
    | ⟨c, hc⟩ => by
      rw [← hc]
      clear hc h
      induction c with
      | zero => exact Nat.le_refl _
      | succ c ih =>
        show B ^ a ≤ B ^ (a + c) * B
        exact Nat.le_trans ih (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hB))

theorem one_le_pow {B : Nat} (hB : 1 ≤ B) : ∀ d : Nat, 1 ≤ B ^ d
  | 0 => Nat.le_refl 1
  | d + 1 => Nat.le_trans (one_le_pow hB d) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hB))

theorem mul_pow_step (B m d : Nat) (hm : m ≤ B) (x : Nat) (hx : x ≤ B ^ d) : m * x ≤ B ^ (d + 1) :=
  Nat.le_trans (Nat.mul_le_mul hm hx) (Nat.le_of_eq (Nat.mul_comm B (B ^ d)))

mutual
theorem dg_bound (K l : Nat) (hK : 1 ≤ K) : ∀ g : OF, fiO g ≤ l → dgO K g ≤ (Nat.max K l) ^ (dpO g)
  | .var _, _ => Nat.le_refl 1
  | .neg f, h => dg_bound K l hK f h
  | .andG ls, h => mul_pow_step _ K _ (le_max_l K l) _ (mdg_bound K l hK ls h)
  | .orG ls, h => mul_pow_step _ K _ (le_max_l K l) _ (mdg_bound K l hK ls h)
  | .modG _ ls, h => mul_pow_step _ K _ (le_max_l K l) _ (mdg_bound K l hK ls h)
  | .orc ls, h => mul_pow_step _ (lenOL ls) _ (Nat.le_trans (Nat.le_trans (le_max_l _ _) h) (le_max_r K l)) _
      (mdg_bound K l hK ls (Nat.le_trans (le_max_r _ _) h))
theorem mdg_bound (K l : Nat) (hK : 1 ≤ K) : ∀ ls : OFL, fiOL ls ≤ l → mdgO K ls ≤ (Nat.max K l) ^ (dpOL ls)
  | .nil, _ => Nat.zero_le _
  | .cons f ls, h =>
    have hB : 1 ≤ Nat.max K l := Nat.le_trans hK (le_max_l K l)
    LibAccModelTr.max_le'
      (Nat.le_trans (dg_bound K l hK f (Nat.le_trans (le_max_l _ _) h)) (pow_le_exp hB (le_max_l _ _)))
      (Nat.le_trans (mdg_bound K l hK ls (Nat.le_trans (le_max_r _ _) h)) (pow_le_exp hB (le_max_r _ _)))
end

/-- the degree method kills every oracle formula of degree bound ≤ D, for every oracle. -/
def DegKill (L : (Nat → Bool) → Bool) (K D : Nat) : Prop :=
  ∀ O : List Bool → Bool, ∀ g : OF, dgO K g ≤ D → ∃ x, evO O x g ≠ L x

/-- **Degree methods localize within the degree budget.** -/
theorem deg_loc (L : (Nat → Bool) → Bool) (K D l d : Nat) (hK : 1 ≤ K) (hM : DegKill L K D)
    (hB : (Nat.max K l) ^ d ≤ D) :
    ∀ O : List Bool → Bool, ∀ g : OF, fiO g ≤ l → dpO g ≤ d → ∃ x, evO O x g ≠ L x :=
  fun O g hl hd => hM O g (Nat.le_trans (dg_bound K l hK g hl)
    (Nat.le_trans (pow_le_exp (Nat.le_trans hK (le_max_l K l)) hd) hB))

theorem mdg_vars (K : Nat) : ∀ n o, mdgO K (varsF o n) ≤ 1
  | 0, _ => Nat.zero_le 1
  | n + 1, o => LibAccModelTr.max_le' (Nat.le_refl 1) (mdg_vars K n (o + 1))

/-- **At degree budget ≥ n the method proves nothing about an n-variable target.** -/
theorem deg_void (L : (Nat → Bool) → Bool) (K D n : Nat) (hJ : JuntaG L n) (hD : n ≤ D) : ¬ DegKill L K D :=
  fun hM => match hJ with
  | ⟨G, hG⟩ =>
    have hdg : dgO K (.orc (varsF 0 n)) ≤ D := by
      show lenOL (varsF 0 n) * mdgO K (varsF 0 n) ≤ D
      rw [len_vars]
      exact Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_left n (mdg_vars K n 0)) (Nat.le_of_eq (Nat.mul_one n))) hD
    match hM G (.orc (varsF 0 n)) hdg with
    | ⟨x, hx⟩ => hx (by show G (valO G x (varsF 0 n)) = L x; rw [val_vars]; exact (hG x).symm)

end LibAccMagDeg

#print axioms LibAccMagDeg.le_max_l
#print axioms LibAccMagDeg.le_max_r
#print axioms LibAccMagDeg.pow_le_exp
#print axioms LibAccMagDeg.one_le_pow
#print axioms LibAccMagDeg.mul_pow_step
#print axioms LibAccMagDeg.dg_bound
#print axioms LibAccMagDeg.mdg_bound
#print axioms LibAccMagDeg.deg_loc
#print axioms LibAccMagDeg.mdg_vars
#print axioms LibAccMagDeg.deg_void
