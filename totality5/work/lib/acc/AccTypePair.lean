/-
  lib/acc/AccTypePair.lean — T46 shared library, P vs NP cell 5' (round 1253, conflict count inside one weight type).
  type_pairs: in a circuit as in AccTypeL.typeL_circ, a list of good positions (Good: the input x0 is 0 there,
  below n, every large gate has one common weight there) in which each position conflicts with at most K positions
  of the list has length at most 10 (K + 1). Greedy (AccIndepGreedy) plus typeL_circ on its first eleven picks.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTypeL
import lib.acc.AccIndepGreedy
namespace LibAccTypePair
open LibMod (md)
open LibAccXm6W (cntGW)
open LibAccSqAdd (setB)
open LibAccE2Polar (e2)
open LibAccIndep6Circ (Hd PW Zs LtL)
open LibAccTypeL (gatesOf HdW EqW typeL_circ)
open LibAccIndepGreedy (cf cnt AllP greedy pw_greedy len_greedy allP_greedy)

/-- First m elements. -/
def tk : Nat → List Nat → List Nat
  | 0, _ => []
  | _ + 1, [] => []
  | m + 1, p :: l => p :: tk m l

theorem hd_tk (G : List (List Nat × Nat)) (p : Nat) : ∀ (m : Nat) (l : List Nat), Hd G p l → Hd G p (tk m l)
  | 0, _, _ => trivial
  | _ + 1, [], _ => trivial
  | m + 1, _ :: l, h => ⟨h.1, hd_tk G p m l h.2⟩

theorem pw_tk (G : List (List Nat × Nat)) : ∀ (m : Nat) (l : List Nat), PW G l → PW G (tk m l)
  | 0, _, _ => trivial
  | _ + 1, [], _ => trivial
  | m + 1, p :: l, h => ⟨hd_tk G p m l h.1, pw_tk G m l h.2⟩

theorem allP_tk {P : Nat → Prop} : ∀ (m : Nat) (l : List Nat), AllP P l → AllP P (tk m l)
  | 0, _, _ => trivial
  | _ + 1, [], _ => trivial
  | m + 1, _ :: l, h => ⟨h.1, allP_tk m l h.2⟩

theorem len_tk : ∀ (m : Nat) (l : List Nat), m ≤ l.length → (tk m l).length = m
  | 0, _, _ => rfl
  | _ + 1, [], h => absurd h (Nat.not_succ_le_zero _)
  | m + 1, _ :: l, h => congrArg Nat.succ (len_tk m l (Nat.le_of_succ_le_succ h))

/-- Pointwise condition: x0 is 0 at p, p is below n, every large gate has its common weight at p. -/
def Good (L : List (List Nat × Nat × Nat)) (x0 : List Bool) (n p : Nat) : Prop :=
  setB x0 p false = x0 ∧ p < n ∧ HdW L p

theorem zs_of (L : List (List Nat × Nat × Nat)) (x0 : List Bool) (n : Nat) : ∀ l : List Nat, AllP (Good L x0 n) l → Zs x0 l
  | [], _ => trivial
  | _ :: l, h => ⟨h.1.1, zs_of L x0 n l h.2⟩

theorem lt_of (L : List (List Nat × Nat × Nat)) (x0 : List Bool) (n : Nat) : ∀ l : List Nat, AllP (Good L x0 n) l → LtL n l
  | [], _ => trivial
  | _ :: l, h => ⟨h.1.2.1, lt_of L x0 n l h.2⟩

theorem eq_of (L : List (List Nat × Nat × Nat)) (x0 : List Bool) (n : Nat) : ∀ l : List Nat, AllP (Good L x0 n) l → EqW L l
  | [], _ => trivial
  | _ :: l, h => ⟨h.1.2.2, eq_of L x0 n l h.2⟩

theorem mul_le_10 (K s : Nat) (h : s ≤ 10) : (K + 1) * s ≤ 10 * (K + 1) :=
  Nat.le_trans (Nat.mul_le_mul_left (K + 1) h) (Nat.le_of_eq (Nat.mul_comm (K + 1) 10))

/-- **type_pairs.** In a circuit as in typeL_circ, a list of good positions (x0 is 0 there, below n, every large
    gate has one common weight there) in which every position conflicts (equal, or shares a gate of G) with at most
    K positions of the list has length at most 10 (K + 1). -/
theorem type_pairs (n : Nat) (L : List (List Nat × Nat × Nat)) (G : List (List Nat × Nat)) (ψ : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = n → ψ (md 6 (cntGW (gatesOf L ++ G) x)) = e2 x)
    (x0 : List Bool) (hx : x0.length = n) (K : Nat) (l : List Nat) (hg : AllP (Good L x0 n) l)
    (hK : AllP (fun p => cnt (cf G p) l ≤ K) l) : l.length ≤ 10 * (K + 1) := by
  have hl := len_greedy G K l.length l (Nat.le_refl _) hK
  generalize hs : greedy G l.length l = s at hl
  have hpw : PW G s := hs ▸ pw_greedy G l.length l
  have hgs : AllP (Good L x0 n) s := hs ▸ allP_greedy G l.length l hg
  cases Nat.lt_or_ge 10 s.length with
  | inl h11 =>
    have h11' : 11 ≤ s.length := h11
    exact absurd (typeL_circ n L G ψ hc x0 hx (tk 11 s) (len_tk 11 s h11') (pw_tk G 11 s hpw)
      (eq_of L x0 n _ (allP_tk 11 s hgs)) (zs_of L x0 n _ (allP_tk 11 s hgs)) (lt_of L x0 n _ (allP_tk 11 s hgs)))
      (fun f => f)
  | inr h10 => exact Nat.le_trans hl (mul_le_10 K s.length h10)

end LibAccTypePair

#print axioms LibAccTypePair.hd_tk
#print axioms LibAccTypePair.pw_tk
#print axioms LibAccTypePair.allP_tk
#print axioms LibAccTypePair.len_tk
#print axioms LibAccTypePair.zs_of
#print axioms LibAccTypePair.lt_of
#print axioms LibAccTypePair.eq_of
#print axioms LibAccTypePair.mul_le_10
#print axioms LibAccTypePair.type_pairs
