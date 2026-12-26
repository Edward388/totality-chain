/-
  lib/acc/AccTypeWiresN.lean — T46 shared library, P vs NP cell 5' (round 1256, wire bound on all positions).
  type_wires_n: AccTypeWires.type_wires with l = dn n (the positions n-1, ..., 0); the hypotheses that positions are
  below n and occur once are discharged (allP_dn, cnt_lt). n (t + 1) <= T * 10 (t D + 2) (t + 1) + W_G.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTypeWires
namespace LibAccTypeWiresN
open LibMod (md)
open LibAccXm6W (cntGW)
open LibAccE2Polar (e2)
open LibAccIndepGreedy (cnt AllP sumDeg FanL)
open LibAccTypeWires (tyOf anyB type_wires)

/-- The positions n-1, ..., 0. -/
def dn : Nat → List Nat
  | 0 => []
  | n + 1 => n :: dn n

theorem len_dn : ∀ n : Nat, (dn n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (len_dn n)

theorem allP_dn {P : Nat → Prop} : ∀ n : Nat, (∀ p, p < n → P p) → AllP P (dn n)
  | 0, _ => trivial
  | n + 1, h => ⟨h n (Nat.lt_succ_self n), allP_dn n (fun p hp => h p (Nat.lt_succ_of_lt hp))⟩

theorem beq_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (LibMod.beq_true hb) h

theorem cnt_ge (p : Nat) : ∀ n : Nat, n ≤ p → cnt (fun q => Nat.beq q p) (dn n) = 0
  | 0, _ => rfl
  | n + 1, h => by
    show cond (Nat.beq n p) _ _ = 0
    rw [beq_ne (Nat.ne_of_lt h)]
    exact cnt_ge p n (Nat.le_of_succ_le h)

theorem cnt_lt (p : Nat) : ∀ n : Nat, cnt (fun q => Nat.beq q p) (dn n) ≤ 1
  | 0 => Nat.zero_le _
  | n + 1 => by
    show cond (Nat.beq n p) (cnt (fun q => Nat.beq q p) (dn n) + 1) (cnt (fun q => Nat.beq q p) (dn n)) ≤ 1
    cases hb : Nat.beq n p
    · exact cnt_lt p n
    · rw [LibMod.beq_true hb, cnt_ge p p (Nat.le_refl p)]; exact Nat.le_refl 1

/-- **type_wires_n.** The wire bound of AccTypeWires.type_wires on all n positions: if every gate of G reads at most
    D of the positions 0..n-1 and every weight vector over the large gates LG is among the types Ty, then for every t,
    n (t + 1) <= T * 10 (t D + 2) (t + 1) + (wires of G into 0..n-1), T = |Ty|. -/
theorem type_wires_n (n : Nat) (LG G : List (List Nat × Nat)) (ψ : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = n → ψ (md 6 (cntGW (LG ++ G) x)) = e2 x)
    (D t : Nat) (Ty : List (List Nat)) (hF : FanL D (dn n) G)
    (hT : ∀ p, p < n → anyB Ty (tyOf LG p) = true) :
    n * (t + 1) ≤ Ty.length * (10 * (t * D + 2)) * (t + 1) + sumDeg G (dn n) := by
  have h := type_wires n LG G ψ hc D t Ty (dn n) (allP_dn n (fun _ hp => hp))
    (allP_dn n (fun p _ => cnt_lt p n)) hF (allP_dn n hT)
  rw [len_dn] at h
  exact h

end LibAccTypeWiresN

#print axioms LibAccTypeWiresN.len_dn
#print axioms LibAccTypeWiresN.allP_dn
#print axioms LibAccTypeWiresN.beq_ne
#print axioms LibAccTypeWiresN.cnt_ge
#print axioms LibAccTypeWiresN.cnt_lt
#print axioms LibAccTypeWiresN.type_wires_n
