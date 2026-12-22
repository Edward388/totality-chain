import lib.acc.AccDagFan
/-
  lib/acc/AccDagAnd.lean — T46 shared library, P vs NP cell 5' (round 338, wall W53/W58: target AND).
  Arbitrary MOD_6 circuits (AccDagFan: gates f((Σ a_j x_j + Σ w_i g_i) mod 6), f arbitrary, any DAG) with s gates do not
  compute AND_n on n ≥ (2s + 3^k) · 4 (s + 2^h) bits (dag_and). AccBottomFan.bottom_sep gives x ≠ 0 with every input form
  ≡ 0 (mod 6); the complement 1 − x then has the same input-form residues as the all-ones input (sw_not), so every gate
  agrees on 1 and on 1 − x (vec_eq), while AND(1) = 1 and AND(1 − x) = 0. Hence s = Ω(√n) for AND.
    andB, sw_not, vec_eq, sw_pos, andB_true, andB_not, ComputesAnd, dag_and
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccDagAnd
open LibMod
open LibAccMod2Affine (sw)
open LibAccFormTab (sw_false)
open LibAccGenWin (gA)
open LibAccGenBlocks (add6)
open LibAccLayer (lsum)
open LibAccLayGen (lsum_congr)
open LibAccBottomFan (bottom_sep)
open LibAccDagFan (DG gk vecD fG len_fG gA_fG)
open LibAccLucasT (pw3)
open LibAccMixedExp (pw2)

def andB (x : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => andB x n && x n

theorem sw_not (a : Nat → Nat) (x : Nat → Bool) : ∀ n, sw a (fun j => !x j) n + sw a x n = sw a (fun _ => true) n
  | 0 => rfl
  | n + 1 => by
    show sw a (fun j => !x j) n + cond (!x n) (a n) 0 + (sw a x n + cond (x n) (a n) 0) = sw a (fun _ => true) n + a n
    rw [← sw_not a x n]
    generalize sw a (fun j => !x j) n = A
    generalize sw a x n = B
    cases x n
    · show A + a n + (B + 0) = A + B + a n; lib_nat
    · show A + 0 + (B + a n) = A + B + a n; lib_nat

/-- **Gates agree on two inputs whose input forms agree mod 6.** -/
theorem vec_eq (n : Nat) (x1 x2 : Nat → Bool) (C : Nat → DG) (s : Nat)
    (hz : ∀ k, k < s → md 6 (sw (C k).1 x1 n) = md 6 (sw (C k).1 x2 n)) : ∀ k, k ≤ s → ∀ i, vecD n x1 C k i = vecD n x2 C k i
  | 0, _, _ => rfl
  | k + 1, hk, i => by
    have ih := vec_eq n x1 x2 C s hz k (Nat.le_of_succ_le hk)
    show cond (Nat.beq i k) (gk n x1 (C k) k (vecD n x1 C k)) (vecD n x1 C k i)
      = cond (Nat.beq i k) (gk n x2 (C k) k (vecD n x2 C k)) (vecD n x2 C k i)
    have eg : gk n x1 (C k) k (vecD n x1 C k) = gk n x2 (C k) k (vecD n x2 C k) := by
      show (C k).2.2 (md 6 (sw (C k).1 x1 n + lsum (C k).2.1 (vecD n x1 C k) k))
        = (C k).2.2 (md 6 (sw (C k).1 x2 n + lsum (C k).2.1 (vecD n x2 C k) k))
      rw [lsum_congr (C k).2.1 _ _ ih k, add6 _ _ _ _ (hz k hk) rfl]
    rw [eg, ih i]

theorem sw_pos (x : Nat → Bool) : ∀ n, sw (fun _ => 1) x n ≠ 0 → ∃ j, j < n ∧ x j = true
  | 0, h => absurd rfl h
  | n + 1, h => by
    cases q : x n
    · have h' : sw (fun _ => 1) x n ≠ 0 := by
        intro e; apply h
        show sw (fun _ => 1) x n + cond (x n) 1 0 = 0
        rw [q, e]; rfl
      match sw_pos x n h' with
      | ⟨j, hj, hx⟩ => exact ⟨j, Nat.lt_succ_of_lt hj, hx⟩
    · exact ⟨n, Nat.lt_succ_self n, q⟩

theorem andB_true : ∀ n, andB (fun _ => true) n = true
  | 0 => rfl
  | n + 1 => by show (andB (fun _ => true) n && true) = true; rw [andB_true n]; rfl

theorem andB_not (x : Nat → Bool) : ∀ n j, j < n → x j = true → andB (fun i => !x i) n = false
  | 0, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | n + 1, j, hj, hx => by
    show (andB (fun i => !x i) n && !x n) = false
    match Nat.lt_or_ge j n with
    | .inl q => rw [andB_not x n j q hx]; rfl
    | .inr q =>
      have e : j = n := Nat.le_antisymm (Nat.le_of_lt_succ hj) q
      have hn : x n = true := e ▸ hx
      rw [hn]
      cases andB (fun i => !x i) n <;> rfl

def ComputesAnd (n : Nat) (C : Nat → DG) (s o : Nat) : Prop :=
  ∀ x : Nat → Bool, vecD n x C s o = cond (andB x n) 1 0

/-- **Arbitrary MOD_6 circuits (any depth, any DAG, arbitrary gate functions of sums mod 6) with s gates do not compute
  AND on n ≥ (2s + 3^k) · 4 (s + 2^h) bits, s < 2 · 3^k, s < 4 · 2^h: s = Ω(√n).** -/
theorem dag_and (n : Nat) (C : Nat → DG) (s o k h : Nat) (hs3 : s < 2 * pw3 k) (hs2 : s < 4 * pw2 h)
    (hn : (2 * s + pw3 k) * (4 * (s + pw2 h)) ≤ n) : ¬ ComputesAnd n C s o := by
  intro hf
  have l := len_fG C s
  have hs3' : (fG C s).length < 2 * pw3 k := by rw [l]; exact hs3
  have hs2' : (fG C s).length < 4 * pw2 h := by rw [l]; exact hs2
  have hW : 4 * ((fG C s).length + pw2 h) ≤ 4 * (s + pw2 h) := by rw [l]; exact Nat.le_refl _
  have hn' : (2 * (fG C s).length + pw3 k) * (4 * (s + pw2 h)) ≤ n := by rw [l]; exact hn
  match bottom_sep (fG C s) k h (4 * (s + pw2 h)) n hs3' hs2' hW hn' with
  | ⟨x, hz, h5⟩ =>
    have hz' := gA_fG C n x s hz
    have heq : ∀ k, k < s → md 6 (sw (C k).1 (fun j => !x j) n) = md 6 (sw (C k).1 (fun _ => true) n) := by
      intro k hk
      rw [← sw_not (C k).1 x n, add6 _ _ _ 0 rfl (hz' k hk), Nat.add_zero]
    have hne : sw (fun _ => 1) x n ≠ 0 := by
      intro e; apply h5; rw [e]; rfl
    match sw_pos x n hne with
    | ⟨j, hj, hx⟩ =>
      have e := vec_eq n (fun i => !x i) (fun _ => true) C s heq s (Nat.le_refl s) o
      rw [hf, hf, andB_true, andB_not x n j hj hx] at e
      exact absurd e (by decide)

end LibAccDagAnd

#print axioms LibAccDagAnd.sw_not
#print axioms LibAccDagAnd.vec_eq
#print axioms LibAccDagAnd.sw_pos
#print axioms LibAccDagAnd.andB_true
#print axioms LibAccDagAnd.andB_not
#print axioms LibAccDagAnd.dag_and
