import lib.acc.AccBottomFan
import lib.acc.AccLayGen
/-
  lib/acc/AccDagFan.lean — T46 shared library, P vs NP cell 5' (round 337, walls W57/W58: arbitrary MOD_6 circuits).
  Circuits as DAGs: gate k (k < s) is C k = (a, w, f) with value f((Σ_j a_j x_j + Σ_{i<k} w_i g_i) mod 6), where g_i
  are the values of the earlier gates (vecD; the gate functions f are arbitrary, any gate may read any input and any
  earlier gate, no depth bound); the output is gate o (ComputesDag). AccBottomFan.bottom_sep gives a nonzero input x on
  which every input form Σ a_j x_j of every gate is ≡ 0 (mod 6) and |x| ≢ 0 (mod 5); then every gate has the same
  value on x and on 0 (vec_same), so the circuit cannot compute MOD_5 (dag_fan): a MOD_6 circuit of any depth with
  s gates, s < 2 · 3^k, s < 4 · 2^h, computing MOD_5 on n ≥ (2s + 3^k) · 4 (s + 2^h) bits does not exist, i.e. it
  needs s = Ω(√n) gates.
    DG, gk, vecD, ComputesDag, fG, len_fG, gA_fG, vec_same, dag_fan
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccDagFan
open LibMod
open LibAccMod2Affine (sw)
open LibAccFormTab (sw_false)
open LibAccGenWin (gA)
open LibAccGenBlocks (add6)
open LibAccLayer (lsum)
open LibAccLayGen (lsum_congr)
open LibAccBottomFan (bottom_sep)
open LibAccLucasT (pw3)
open LibAccMixedExp (pw2)

/-- a gate: input weights a, gate weights w, function f of the sum mod 6. -/
abbrev DG := Prod (Nat → Nat) (Prod (Nat → Nat) (Nat → Nat))

def gk (n : Nat) (x : Nat → Bool) (g : DG) (k : Nat) (v : Nat → Nat) : Nat := g.2.2 (md 6 (sw g.1 x n + lsum g.2.1 v k))

/-- the values of gates 0 … k − 1 (0 beyond). -/
def vecD (n : Nat) (x : Nat → Bool) (C : Nat → DG) : Nat → Nat → Nat
  | 0 => fun _ => 0
  | k + 1 => fun i => cond (Nat.beq i k) (gk n x (C k) k (vecD n x C k)) (vecD n x C k i)

def ComputesDag (n : Nat) (C : Nat → DG) (s o : Nat) : Prop :=
  ∀ x : Nat → Bool, vecD n x C s o = cond (Nat.beq (md 5 (sw (fun _ => 1) x n)) 0) 1 0

/-- the input forms, last gate first. -/
def fG (C : Nat → DG) : Nat → List (Prod Nat (Prod (Nat → Nat) (Nat → Nat)))
  | 0 => []
  | k + 1 => (1, ((C k).1, fun r => r)) :: fG C k

theorem len_fG (C : Nat → DG) : ∀ s, (fG C s).length = s
  | 0 => rfl
  | s + 1 => by show (fG C s).length + 1 = s + 1; rw [len_fG C s]

theorem gA_fG (C : Nat → DG) (n : Nat) (x : Nat → Bool) : ∀ s,
    (∀ i, i < (fG C s).length → md 6 (sw (gA (fG C s) i) x n) = 0) → ∀ k, k < s → md 6 (sw (C k).1 x n) = 0
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | s + 1, h, k, hk => by
    match Nat.lt_or_ge k s with
    | .inl q =>
      exact gA_fG C n x s (fun i hi => h (i + 1) (Nat.succ_lt_succ hi)) k q
    | .inr q =>
      have e : k = s := Nat.le_antisymm (Nat.le_of_lt_succ hk) q
      rw [e]
      exact h 0 (Nat.succ_pos _)

/-- **If every input form vanishes mod 6 on x, every gate has the same value on x and on 0.** -/
theorem vec_same (n : Nat) (x : Nat → Bool) (C : Nat → DG) (s : Nat)
    (hz : ∀ k, k < s → md 6 (sw (C k).1 x n) = 0) : ∀ k, k ≤ s → ∀ i, vecD n x C k i = vecD n (fun _ => false) C k i
  | 0, _, _ => rfl
  | k + 1, hk, i => by
    have ih := vec_same n x C s hz k (Nat.le_of_succ_le hk)
    show cond (Nat.beq i k) (gk n x (C k) k (vecD n x C k)) (vecD n x C k i)
      = cond (Nat.beq i k) (gk n (fun _ => false) (C k) k (vecD n (fun _ => false) C k)) (vecD n (fun _ => false) C k i)
    have eg : gk n x (C k) k (vecD n x C k) = gk n (fun _ => false) (C k) k (vecD n (fun _ => false) C k) := by
      show (C k).2.2 (md 6 (sw (C k).1 x n + lsum (C k).2.1 (vecD n x C k) k))
        = (C k).2.2 (md 6 (sw (C k).1 (fun _ => false) n + lsum (C k).2.1 (vecD n (fun _ => false) C k) k))
      rw [lsum_congr (C k).2.1 _ _ ih k]
      have e6 : md 6 (sw (C k).1 x n + lsum (C k).2.1 (vecD n (fun _ => false) C k) k)
          = md 6 (sw (C k).1 (fun _ => false) n + lsum (C k).2.1 (vecD n (fun _ => false) C k) k) := by
        apply add6 _ _ _ _ _ rfl
        rw [hz k hk, sw_false]
        rfl
      rw [e6]
    rw [eg, ih i]

/-- **Arbitrary MOD_6 circuits (any depth, any DAG, arbitrary gate functions of sums mod 6) with s gates do not compute
  MOD_5 on n ≥ (2s + 3^k) · 4 (s + 2^h) bits, s < 2 · 3^k, s < 4 · 2^h: s = Ω(√n).** -/
theorem dag_fan (n : Nat) (C : Nat → DG) (s o k h : Nat) (hs3 : s < 2 * pw3 k) (hs2 : s < 4 * pw2 h)
    (hn : (2 * s + pw3 k) * (4 * (s + pw2 h)) ≤ n) : ¬ ComputesDag n C s o := by
  intro hf
  have l := len_fG C s
  have hs3' : (fG C s).length < 2 * pw3 k := by rw [l]; exact hs3
  have hs2' : (fG C s).length < 4 * pw2 h := by rw [l]; exact hs2
  have hW : 4 * ((fG C s).length + pw2 h) ≤ 4 * (s + pw2 h) := by rw [l]; exact Nat.le_refl _
  have hn' : (2 * (fG C s).length + pw3 k) * (4 * (s + pw2 h)) ≤ n := by rw [l]; exact hn
  match bottom_sep (fG C s) k h (4 * (s + pw2 h)) n hs3' hs2' hW hn' with
  | ⟨x, hz, h5⟩ =>
    have e := vec_same n x C s (gA_fG C n x s hz) s (Nat.le_refl s) o
    rw [hf x, hf (fun _ => false), sw_false] at e
    have e0 : md 5 0 = 0 := rfl
    rw [e0] at e
    revert e h5
    generalize md 5 (sw (fun _ => 1) x n) = r
    intro h5 e
    cases q : Nat.beq r 0
    · rw [q] at e; exact absurd e (by decide)
    · exact h5 (Nat.eq_of_beq_eq_true q)

end LibAccDagFan

#print axioms LibAccDagFan.len_fG
#print axioms LibAccDagFan.gA_fG
#print axioms LibAccDagFan.vec_same
#print axioms LibAccDagFan.dag_fan
