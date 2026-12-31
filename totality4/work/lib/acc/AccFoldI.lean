/-
  lib/acc/AccFoldI.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, step B1 (C3)): the folding step of
  Beigel–Tarui Lemma 2.8 at the level of gate-variable polynomials, so that it can be repeated layer by layer: the layer
  below is a list of gate-variable polynomials Q i (0/1 modulo m at the point v), they are amplified j times and
  substituted into the polynomial r above.
    amp1 q, ampI j q      3q^2 - 2q^3 and its j-fold iterate      evalI_ampI: value ampN j (evalI q v)
    aN j n                3 n^2 + 2 n^3 iterated                   norm_ampI: norm (ampI j q) = aN j (norm q)
    fold_stepI            bmod (m^(2^j)) (r ∘ ampI j ∘ Q)(v) = r (bmod m ∘ Q (v))   when 2 norm r < m^(2^j)
    norm_foldI            norm (r ∘ ampI j ∘ Q) ≤ norm r · (aN j B)^D   (norm Q i ≤ B, 1 ≤ B, masks ≤ D gates)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSubstI
import lib.acc.AccFoldStep

namespace LibAccFoldI
open LibInt LibAccModAmp LibAccBMod LibAccEvalI LibAccGateI LibAccNormI LibAccSubstI LibAccFoldStep

def amp1 (q : PolI) : PolI := scI 3 (mulI q q) ++ scI (-2) (mulI (mulI q q) q)

def ampI : Nat → PolI → PolI
  | 0, q => q
  | j + 1, q => amp1 (ampI j q)

theorem evalI_amp1 (q : PolI) (v : Nat → Int) : evalI (amp1 q) v = amp (evalI q v) := by
  show evalI (scI 3 (mulI q q) ++ scI (-2) (mulI (mulI q q) q)) v = amp (evalI q v)
  rw [evalI_app, evalI_scI, evalI_scI, evalI_mulI, evalI_mulI, evalI_mulI]
  unfold amp; generalize evalI q v = x; lib_int

theorem evalI_ampI (v : Nat → Int) : ∀ j q, evalI (ampI j q) v = ampN j (evalI q v)
  | 0, _ => rfl
  | j + 1, q => by
    show evalI (amp1 (ampI j q)) v = amp (ampN j (evalI q v))
    rw [evalI_amp1, evalI_ampI v j q]

/-- the norm of the j-fold amplifier on a polynomial of norm n. -/
def aN : Nat → Nat → Nat
  | 0, n => n
  | j + 1, n => 3 * (aN j n * aN j n) + 2 * (aN j n * aN j n * aN j n)

theorem norm_amp1 (q : PolI) : norm (amp1 q) = 3 * (norm q * norm q) + 2 * (norm q * norm q * norm q) := by
  show norm (scI 3 (mulI q q) ++ scI (-2) (mulI (mulI q q) q)) = _
  rw [norm_app, norm_scI, norm_scI, norm_mulI, norm_mulI, norm_mulI]
  rfl

theorem norm_ampI : ∀ j q, norm (ampI j q) = aN j (norm q)
  | 0, _ => rfl
  | j + 1, q => by
    show norm (amp1 (ampI j q)) = _
    rw [norm_amp1, norm_ampI j q]
    rfl

theorem aN_mono : ∀ (j : Nat) {n n' : Nat}, n ≤ n' → aN j n ≤ aN j n'
  | 0, _, _, h => h
  | j + 1, _, _, h => by
    have a := aN_mono j h
    exact Nat.add_le_add (Nat.mul_le_mul_left 3 (Nat.mul_le_mul a a))
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul a a) a))

theorem le_amp : ∀ x : Nat, x ≤ 3 * (x * x) + 2 * (x * x * x)
  | 0 => Nat.zero_le _
  | x + 1 => by
    have h1 : x + 1 ≤ (x + 1) * (x + 1) := Nat.le.intro (show (x + 1) + x * (x + 1) = (x + 1) * (x + 1) by lib_nat)
    have h2 : (x + 1) * (x + 1) ≤ 3 * ((x + 1) * (x + 1)) := by
      generalize (x + 1) * (x + 1) = y
      exact Nat.le.intro (show y + 2 * y = 3 * y by lib_nat)
    exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_add_right _ _))

theorem le_aN (n : Nat) : ∀ j, n ≤ aN j n
  | 0 => Nat.le_refl n
  | j + 1 => Nat.le_trans (le_aN n j) (le_amp (aN j n))

/-- **The folding step on gate-variable polynomials.** -/
theorem fold_stepI {m : Nat} (hm : 0 < m) (j : Nat) (Q : Nat → PolI) (v : Nat → Int)
    (h01 : ∀ i, bmod m (evalI (Q i) v) = 0 ∨ bmod m (evalI (Q i) v) = 1)
    (r : PolI) (hN : 2 * norm r < sqNat m j) :
    bmod (sqNat m j) (evalI (substI (fun i => ampI j (Q i)) r) v) = evalI r (fun i => bmod m (evalI (Q i) v)) := by
  have e : evalI r (fun i => evalI (ampI j (Q i)) v) = evalI r (fun i => ampN j (evalI (Q i) v)) :=
    evalI_congr (fun i => evalI_ampI v j (Q i)) r
  rw [evalI_substI, e]
  exact fact27 hm j (fun i => evalI (Q i) v) h01 r hN

/-- **Norm of the folded polynomial.** -/
theorem norm_foldI (j : Nat) (Q : Nat → PolI) {B D : Nat} (hB : 1 ≤ B) (hQ : ∀ i, norm (Q i) ≤ B)
    (r : PolI) (hr : degLe D r) : norm (substI (fun i => ampI j (Q i)) r) ≤ norm r * aN j B ^ D :=
  norm_substI_le (fun i => ampI j (Q i)) (Nat.le_trans hB (le_aN B j))
    (fun i => by rw [norm_ampI]; exact aN_mono j (hQ i)) r hr

end LibAccFoldI

#print axioms LibAccFoldI.evalI_ampI
#print axioms LibAccFoldI.norm_ampI
#print axioms LibAccFoldI.aN_mono
#print axioms LibAccFoldI.le_aN
#print axioms LibAccFoldI.fold_stepI
#print axioms LibAccFoldI.norm_foldI

#print axioms LibAccFoldI.evalI_amp1
#print axioms LibAccFoldI.norm_amp1
#print axioms LibAccFoldI.le_amp
