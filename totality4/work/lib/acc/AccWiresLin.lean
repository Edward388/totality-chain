/-
  lib/acc/AccWiresLin.lean — T46 shared library, P vs NP cell 5' (round 1217, W66fixlin).
  wires_lin: in every depth-2 circuit of standard MOD_6 gates on n inputs (any weights, any top) computing the second
  count bit, at most five positions are read by no gate (unr: weight 0 mod 6 in every gate), so the circuit has at
  least n - 5 wires. Six unread positions would give the all-zero input and a six-ones input the same gate count
  (AccSymLog.sym_subM). mk, len_mk, get_mk, col_unr.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSymLog
namespace LibAccWiresLin
open LibMod (md)
open LibAccB2Walsh (cntB)
open LibAccXm6W (cntGW allW)
open LibAccE2Polar (e2)
open LibAccSqAdd (wAt)
open LibAccSymSub (getB)
open LibAccSymLog (ColM allColM sym_subM tk len_tk le_tk cnt_tk and_l and_r beq_eq getB_nil)

/-- Position i is read by no gate of G (every weight on it is 0 mod 6). -/
def unr : List (List Nat × Nat) → Nat → Bool
  | [], _ => true
  | (ws, _) :: G, i => Nat.beq (md 6 (wAt ws i)) 0 && unr G i

/-- Mask of unread positions k, k+1, ..., k+m-1. -/
def mk (G : List (List Nat × Nat)) : Nat → Nat → List Bool
  | _, 0 => []
  | k, m + 1 => unr G k :: mk G (k + 1) m

theorem len_mk (G : List (List Nat × Nat)) : ∀ k m : Nat, (mk G k m).length = m
  | _, 0 => rfl
  | k, m + 1 => by show (mk G (k + 1) m).length + 1 = m + 1; rw [len_mk G (k + 1) m]

theorem get_mk (G : List (List Nat × Nat)) : ∀ (k m i : Nat), getB (mk G k m) i = true → unr G (k + i) = true
  | _, 0, i, h => by rw [show mk G _ 0 = [] from rfl, getB_nil] at h; exact Bool.noConfusion h
  | _, _ + 1, 0, h => h
  | k, m + 1, i + 1, h => by
    have t := get_mk G (k + 1) m i h
    rw [show k + 1 + i = k + (i + 1) by generalize k = a; generalize i = b; lib_nat] at t
    exact t

theorem col_unr : ∀ (n : Nat) (G : List (List Nat × Nat)), allW n G → ∀ y : List Bool,
    (∀ i, getB y i = true → unr G i = true) → allColM n y G
  | _, [], _, _, _ => trivial
  | n, (_, _) :: G, hG, y, hy =>
    ⟨hG.1, ⟨0, fun i hi => beq_eq _ 0 (and_l _ _ (hy i hi))⟩,
      col_unr n G hG.2 y (fun i hi => and_r _ _ (hy i hi))⟩

/-- **wires_lin (W66fixlin).** In every depth-2 circuit of standard MOD_6 gates on n inputs (any weights, any top)
    computing the second count bit, at most five positions are read by no gate (weight 0 mod 6 in every gate);
    so the circuit has at least n - 5 wires. -/
theorem wires_lin (n : Nat) (G : List (List Nat × Nat)) (hG : allW n G) (φ : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = n → φ (cntGW G x) = e2 x) : cntB (mk G 0 n) ≤ 5 :=
  match Nat.lt_or_ge (cntB (mk G 0 n)) 6 with
  | Or.inl h => Nat.le_of_lt_succ h
  | Or.inr h => by
    have hy : (tk (mk G 0 n) 6).length = n := by rw [len_tk, len_mk]
    have hcol : allColM n (tk (mk G 0 n) 6) G := col_unr n G hG _ (fun i hi => by
      have t := get_mk G 0 n i (le_tk _ 6 i hi)
      rw [Nat.zero_add] at t
      exact t)
    exact absurd (sym_subM n G _ hy (cnt_tk _ 6 h) hcol φ hc) (fun f => f)

end LibAccWiresLin

#print axioms LibAccWiresLin.wires_lin
#print axioms LibAccWiresLin.col_unr
#print axioms LibAccWiresLin.get_mk
#print axioms LibAccWiresLin.len_mk
