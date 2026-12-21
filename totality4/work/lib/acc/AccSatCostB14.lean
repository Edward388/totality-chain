/-
  lib/acc/AccSatCostB14.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), window 5 request M4 (2026-12-20 09:06),
  fourteenth piece of the counted build (AccSatCostB): term counts and widths of the gate polynomials gatePol k g s of every
  gate kind (AND, OR, pass, MOD p^e; AccGatePolL), from the blocks of AccSatCostB13. With n wires, t rounds and exponent e:
    nT_andRS, wd_andRS     nT = (1 + (2n)^k)^t, width ≤ t·k
    nT_prodR, wd_prodR     nT = (1 + n^k)^t, width ≤ t·k
    nT_prodE, wd_prodE     nT ≤ (1 + (2^n)^k)^e, width ≤ e·(k·n)
    gA, gW, gatePolW_le    every kind: nT ≤ gA k n t e, width ≤ gW k n t e
    nT_wireQ, wd_wireQ, gatePol_le
                           after the wire substitution: nT (gatePol k g s) ≤ gA·2^gW, width ≤ gW
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSatCostB13

namespace LibAccSatCostB14
open LibAccGateI LibAccSubstI LibAccSatCostB7 LibAccSatCostB8 LibAccSatCostB9 LibAccSatCostB10 LibAccSatCostB13
  LibAccAndRS LibAccOrRS LibAccRSCount LibAccGatePolL LibAccWirePol LibAccLayerC

theorem pow_base {a b : Nat} (h : a ≤ b) : ∀ K : Nat, a ^ K ≤ b ^ K
  | 0 => Nat.le_refl 1
  | K + 1 => Nat.mul_le_mul (pow_base h K) h

theorem nT_neg1 (r : List (Int × List Nat)) : nT (constI 1 ++ scI (-1) r) = 1 + nT r := by
  rw [nT_app, nT_scI]; rfl

theorem wd_neg1 (W : Nat) (r : List (Int × List Nat)) (h : WdLe W r) : WdLe W (constI 1 ++ scI (-1) r) :=
  wd_app W _ _ (wd_constI W 1) (wd_scI W (-1) r h)

theorem nT_andRS (k : Nat) (ys : List Nat) : ∀ as : List (List Nat), nT (andRS k ys as) = (1 + (2 * ys.length) ^ k) ^ as.length
  | [] => rfl
  | a :: as => by
    show nT (mulI (constI 1 ++ scI (-1) (powI (linN ys a) k)) (andRS k ys as)) = (1 + (2 * ys.length) ^ k) ^ as.length * _
    rw [nT_mulI, nT_neg1, nT_powI, nT_linN, nT_andRS k ys as]; exact Nat.mul_comm _ _

theorem wd_andRS (k : Nat) (ys : List Nat) : ∀ as : List (List Nat), WdLe (as.length * k) (andRS k ys as)
  | [] => wd_constI _ 1
  | a :: as => by
    show WdLe ((as.length + 1) * k) (mulI (constI 1 ++ scI (-1) (powI (linN ys a) k)) (andRS k ys as))
    rw [Nat.succ_mul, Nat.add_comm]
    have h := wd_powI 1 (linN ys a) (wd_linN ys a) k
    rw [Nat.mul_one] at h
    exact wd_mulI k _ _ _ (wd_neg1 k _ h) (wd_andRS k ys as)

theorem nT_prodR (k : Nat) (ys : List Nat) : ∀ as : List (List Nat), nT (prodR k ys as) = (1 + ys.length ^ k) ^ as.length
  | [] => rfl
  | a :: as => by
    show nT (mulI (constI 1 ++ scI (-1) (powI (linI ys a) k)) (prodR k ys as)) = (1 + ys.length ^ k) ^ as.length * _
    rw [nT_mulI, nT_neg1, nT_powI, nT_linI, nT_prodR k ys as]; exact Nat.mul_comm _ _

theorem wd_prodR (k : Nat) (ys : List Nat) : ∀ as : List (List Nat), WdLe (as.length * k) (prodR k ys as)
  | [] => wd_constI _ 1
  | a :: as => by
    show WdLe ((as.length + 1) * k) (mulI (constI 1 ++ scI (-1) (powI (linI ys a) k)) (prodR k ys as))
    rw [Nat.succ_mul, Nat.add_comm]
    have h := wd_powI 1 (linI ys a) (wd_linI ys a) k
    rw [Nat.mul_one] at h
    exact wd_mulI k _ _ _ (wd_neg1 k _ h) (wd_prodR k ys as)

theorem nT_factI (k : Nat) (ys : List Nat) (i : Nat) : nT (factI k ys i) ≤ 1 + (2 ^ ys.length) ^ k := by
  show nT (constI 1 ++ scI (-1) (powI (esymI ys _) k)) ≤ _
  rw [nT_neg1, nT_powI]
  exact Nat.add_le_add_left (pow_base (nT_esymI ys _) k) 1

theorem wd_factI (k : Nat) (ys : List Nat) (i : Nat) : WdLe (k * ys.length) (factI k ys i) :=
  wd_neg1 _ _ (wd_powI _ _ (wd_esymI ys _) k)

theorem nT_prodE (k : Nat) (ys : List Nat) : ∀ e, nT (prodE k ys e) ≤ (1 + (2 ^ ys.length) ^ k) ^ e
  | 0 => Nat.le_refl 1
  | e + 1 => by
    show nT (mulI (prodE k ys e) (factI k ys e)) ≤ _ * _
    rw [nT_mulI]; exact Nat.mul_le_mul (nT_prodE k ys e) (nT_factI k ys e)

theorem wd_prodE (k : Nat) (ys : List Nat) : ∀ e, WdLe (e * (k * ys.length)) (prodE k ys e)
  | 0 => by rw [Nat.zero_mul]; exact wd_constI 0 1
  | e + 1 => by
    show WdLe ((e + 1) * (k * ys.length)) (mulI (prodE k ys e) (factI k ys e))
    rw [Nat.succ_mul]
    exact wd_mulI _ _ _ _ (wd_prodE k ys e) (wd_factI k ys e)

theorem len_range : ∀ (i c : Nat), (rangeFrom i c).length = c
  | _, 0 => rfl
  | i, c + 1 => congrArg (· + 1) (len_range (i + 1) c)

/-- uniform bounds over the gate kinds (n wires, t rounds, exponent e). -/
def gA (k n t e : Nat) : Nat := (1 + (2 * n) ^ k) ^ t + (1 + (1 + n ^ k) ^ t) + (1 + (1 + (2 ^ n) ^ k) ^ e) + 1
def gW (k n t e : Nat) : Nat := t * k + e * (k * n) + 1

theorem gatePolW_le (k : Nat) (g : LG) (s : List (List Nat)) (e : Nat) (he : ∀ p e', g.1 = GK.modK p e' → e' ≤ e) :
    nT (gatePolW k g s) ≤ gA k g.2.length s.length e ∧ WdLe (gW k g.2.length s.length e) (gatePolW k g s) := by
  obtain ⟨kind, ws⟩ := g
  cases kind with
  | andK =>
    show nT (andRS k (rangeFrom 0 ws.length) s) ≤ _ ∧ WdLe _ (andRS k (rangeFrom 0 ws.length) s)
    refine ⟨?_, wd_mono _ _ _ ?_ (wd_andRS k _ s)⟩
    · rw [nT_andRS, len_range]
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  | orK =>
    show nT (constI 1 ++ scI (-1) (prodR k (rangeFrom 0 ws.length) s)) ≤ _ ∧ WdLe _ (constI 1 ++ scI (-1) (prodR k _ s))
    refine ⟨?_, wd_neg1 _ _ (wd_mono _ _ _ ?_ (wd_prodR k _ s))⟩
    · rw [nT_neg1, nT_prodR, len_range]
      exact Nat.le_trans (Nat.le_add_left _ ((1 + (2 * ws.length) ^ k) ^ s.length))
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  | passK =>
    show nT (match ws.length with | 0 => [] | _ + 1 => varI 0) ≤ _ ∧ WdLe _ (match ws.length with | 0 => [] | _ + 1 => varI 0)
    cases ws.length with
    | zero => exact ⟨Nat.zero_le _, trivial⟩
    | succ _ => exact ⟨Nat.le_add_left 1 _, wd_varI _ 0 (Nat.le_add_left 1 _)⟩
  | modK p e' =>
    have hle : e' ≤ e := he p e' rfl
    show nT (constI 1 ++ scI (-1) (prodE k (rangeFrom 0 ws.length) e')) ≤ _ ∧ WdLe _ (constI 1 ++ scI (-1) (prodE k _ e'))
    refine ⟨?_, wd_neg1 _ _ (wd_mono _ _ _ ?_ (wd_prodE k _ e'))⟩
    · rw [nT_neg1]
      have h1 := nT_prodE k (rangeFrom 0 ws.length) e'
      rw [len_range] at h1
      have h2 : (1 + (2 ^ ws.length) ^ k) ^ e' ≤ (1 + (2 ^ ws.length) ^ k) ^ e :=
        pow_mono_e (Nat.le_add_right 1 _) hle
      exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans h1 h2) 1)
        (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
    · rw [len_range]
      exact Nat.le_trans (Nat.mul_le_mul_right _ hle) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))

theorem nT_wireQ : ∀ (ws : List (Nat × Bool)) (j : Nat), nT (wireQ ws j) ≤ 2 ∧ WdLe 1 (wireQ ws j)
  | [], _ => ⟨Nat.zero_le 2, trivial⟩
  | w :: _, 0 => by
    show nT (wirePol w) ≤ 2 ∧ WdLe 1 (wirePol w)
    obtain ⟨y, b⟩ := w
    cases b with
    | false => exact ⟨Nat.le_succ 1, wd_varI 1 y (Nat.le_refl 1)⟩
    | true => exact ⟨Nat.le_refl 2, wd_notI 1 _ (wd_varI 1 y (Nat.le_refl 1))⟩
  | _ :: ws, j + 1 => nT_wireQ ws j

/-- **Size of a gate polynomial.** -/
theorem gatePol_le (k : Nat) (g : LG) (s : List (List Nat)) (e : Nat) (he : ∀ p e', g.1 = GK.modK p e' → e' ≤ e) :
    nT (gatePol k g s) ≤ gA k g.2.length s.length e * 2 ^ gW k g.2.length s.length e ∧
      WdLe (gW k g.2.length s.length e) (gatePol k g s) := by
  have hw := gatePolW_le k g s e he
  have h1 := nT_substI (wireQ g.2) 2 _ (by decide) (fun i => (nT_wireQ g.2 i).1) _ hw.2
  have h2 := wd_substI (wireQ g.2) 1 _ (fun i => (nT_wireQ g.2 i).2) _ hw.2
  rw [Nat.mul_one] at h2
  exact ⟨Nat.le_trans h1 (Nat.mul_le_mul_right _ hw.1), h2⟩

end LibAccSatCostB14

#print axioms LibAccSatCostB14.pow_base
#print axioms LibAccSatCostB14.nT_neg1
#print axioms LibAccSatCostB14.wd_neg1
#print axioms LibAccSatCostB14.nT_andRS
#print axioms LibAccSatCostB14.wd_andRS
#print axioms LibAccSatCostB14.nT_prodR
#print axioms LibAccSatCostB14.wd_prodR
#print axioms LibAccSatCostB14.nT_factI
#print axioms LibAccSatCostB14.wd_factI
#print axioms LibAccSatCostB14.nT_prodE
#print axioms LibAccSatCostB14.wd_prodE
#print axioms LibAccSatCostB14.len_range
#print axioms LibAccSatCostB14.gatePolW_le
#print axioms LibAccSatCostB14.nT_wireQ
#print axioms LibAccSatCostB14.gatePol_le
