/-
  lib/acc/AccJzsGates.lean — T46 shared library, P vs NP cell 5' (round 1272, ladder J7).
  gates_sqrt: a depth-2 MOD_6 circuit with r gates, arbitrary weights and arbitrary gate and top functions of the
  residues mod 6 cannot compute the second count bit b2 on n >= (r+2)(2r+3) inputs. Proof: jzs on the weight
  vectors of the inputs (one coordinate per gate) gives inputs x0 (the -1 set) and y (the +1 set) with every gate
  sum equal mod 6 and counts differing by 6 mod 12, so b2 differs while the circuit does not.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccJointZS
namespace LibAccJzsGates
open LibMod (md md_add md_mul_r md_lt md_add_mul)
open LibAccCoverB (sumN sum_add)
open LibAccTernPar (sum_congr)
open LibAccJointZS (md_eq md_sum zsum)

/-- Second bit of the count: count mod 4 is 2 or 3. -/
def b2 (c : Nat) : Bool := Nat.ble 2 (md 4 c)

/-- Depth-2 circuit: gates j < r with weights w j i and output functions f j of the residue mod 6, top psi of the
    sum of outputs mod 6. -/
def circ (n r : Nat) (w f : Nat → Nat → Nat) (ψ : Nat → Bool) (x : Nat → Nat) : Bool :=
  ψ (md 6 (sumN (fun j => f j (md 6 (sumN (fun i => w j i * x i) n))) r))

theorem six_pos : 0 < 6 := Nat.zero_lt_succ 5
theorem four_pos : 0 < 4 := Nat.zero_lt_succ 3
theorem twelve_pos : 0 < 12 := Nat.zero_lt_succ 11

/-- Restriction of a 0/1 function to indices below N. -/
def cut (N : Nat) (g : Nat → Nat) (i : Nat) : Nat := cond (Nat.blt i N) (g i) 0

theorem blt_t {i N : Nat} (h : i < N) : Nat.blt i N = true := Nat.ble_eq_true_of_le h
theorem blt_f {i N : Nat} (h : N ≤ i) : Nat.blt i N = false := by
  cases hb : Nat.blt i N
  · rfl
  · exact absurd (Nat.le_trans (Nat.le_of_ble_eq_true hb) h) (Nat.not_succ_le_self i)

theorem sum_cut (N : Nat) (g h : Nat → Nat) : ∀ m : Nat, sumN (fun i => h i * cut N g i) (N + m) = sumN (fun i => h i * g i) N
  | 0 => sum_congr _ _ N (fun i hi => by unfold cut; rw [blt_t hi]; rfl)
  | m + 1 => by
    show sumN (fun i => h i * cut N g i) (N + m) + h (N + m) * cut N g (N + m) = _
    rw [sum_cut N g h m]
    unfold cut
    rw [blt_f (Nat.le_add_right N m)]; rfl

theorem sum_cut1 (N : Nat) (g : Nat → Nat) (m : Nat) : sumN (cut N g) (N + m) = sumN g N := by
  have := sum_cut N g (fun _ => 1) m
  rw [sum_congr (fun i => 1 * cut N g i) (cut N g) _ (fun i _ => Nat.one_mul _),
    sum_congr (fun i => 1 * g i) g _ (fun i _ => Nat.one_mul _)] at this
  exact this

theorem b2_ne (P Q : Nat) (h : md 4 P = md 4 (Q + 2)) : b2 P ≠ b2 Q := by
  unfold b2
  rw [h, ← LibMod.md_add_l four_pos]
  have hq := md_lt four_pos Q
  generalize md 4 Q = z at *
  match z, hq with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide
  | k + 4, hq => exact absurd (Nat.lt_of_add_lt_add_right (show k + 4 < 0 + 4 from hq)) (Nat.not_lt_zero k)

/-- **gates_sqrt.** A depth-2 MOD_6 circuit with r gates and arbitrary weights cannot compute the second count bit
    on n >= (r+2)(2r+3) inputs. -/
theorem gates_sqrt (n r : Nat) (w f : Nat → Nat → Nat) (ψ : Nat → Bool)
    (hc : ∀ x : Nat → Nat, (∀ i, x i ≤ 1) → circ n r w f ψ x = b2 (sumN x n))
    (hn : (r + 2) * (2 * r + 3) ≤ n) : False := by
  obtain ⟨pf, qf, h1, hz, h12⟩ := LibAccJointZS.jzs r (fun i t => w t i)
  generalize hN : (r + 2) * (2 * r + 3) = N at hz h12 hn
  obtain ⟨m, hm⟩ := Nat.le.dest hn
  subst hm
  have hp1 : ∀ i, cut N pf i ≤ 1 := fun i => by
    unfold cut; cases Nat.blt i N
    · exact Nat.zero_le 1
    · exact Nat.le_trans (Nat.le_add_right _ _) (h1 i)
  have hq1 : ∀ i, cut N qf i ≤ 1 := fun i => by
    unfold cut; cases Nat.blt i N
    · exact Nat.zero_le 1
    · exact Nat.le_trans (Nat.le_add_left _ _) (h1 i)
  have hgate : ∀ j, j < r → md 6 (sumN (fun i => w j i * cut N pf i) (N + m)) = md 6 (sumN (fun i => w j i * cut N qf i) (N + m)) :=
    fun j hj => by
      rw [sum_cut, sum_cut]
      have h0 := hz j hj
      rw [sum_congr _ (fun i => pf i * w j i + 5 * (qf i * w j i)) _ (fun i _ => by lib_nat), sum_add,
        ← LibAccF3Greedy.sum_mul_l] at h0
      have e := LibMod.spec 6 (sumN (fun i => pf i * w j i) N + 5 * sumN (fun i => qf i * w j i) N)
      rw [h0] at e
      generalize LibMod.dv 6 _ = q at e
      rw [sum_congr _ (fun i => pf i * w j i) _ (fun i _ => Nat.mul_comm _ _),
        sum_congr (fun i => w j i * qf i) (fun i => qf i * w j i) _ (fun i _ => Nat.mul_comm _ _)]
      exact md_eq 6 _ _ (sumN (fun i => qf i * w j i) N) q six_pos (by rw [show sumN (fun i => pf i * w j i) N + 6 * sumN (fun i => qf i * w j i) N = (sumN (fun i => pf i * w j i) N + 5 * sumN (fun i => qf i * w j i) N) + sumN (fun i => qf i * w j i) N by lib_nat, e]; lib_nat)
  have hsame : circ (N + m) r w f ψ (cut N pf) = circ (N + m) r w f ψ (cut N qf) := by
    unfold circ
    exact congrArg (fun z => ψ (md 6 z)) (sum_congr _ _ r (fun j hj => by rw [hgate j hj]))
  have hcnt : md 4 (sumN (cut N pf) (N + m)) = md 4 (sumN (cut N qf) (N + m) + 2) := by
    rw [sum_cut1, sum_cut1]
    rw [sum_add, ← LibAccF3Greedy.sum_mul_l] at h12
    have e := LibMod.spec 12 (sumN pf N + 11 * sumN qf N)
    rw [h12] at e
    generalize LibMod.dv 12 _ = q at e
    exact md_eq 4 _ _ (3 * sumN qf N) (3 * q + 1) four_pos (by
      rw [show sumN pf N + 4 * (3 * sumN qf N) = (sumN pf N + 11 * sumN qf N) + sumN qf N by lib_nat, e]; lib_nat)
  have := hc (cut N pf) hp1
  rw [hsame, hc (cut N qf) hq1] at this
  exact b2_ne _ _ hcnt this.symm
end LibAccJzsGates

#print axioms LibAccJzsGates.six_pos
#print axioms LibAccJzsGates.four_pos
#print axioms LibAccJzsGates.twelve_pos
#print axioms LibAccJzsGates.blt_t
#print axioms LibAccJzsGates.blt_f
#print axioms LibAccJzsGates.sum_cut
#print axioms LibAccJzsGates.sum_cut1
#print axioms LibAccJzsGates.b2_ne
#print axioms LibAccJzsGates.gates_sqrt
