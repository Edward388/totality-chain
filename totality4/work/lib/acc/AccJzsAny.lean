/-
  lib/acc/AccJzsAny.lean — T46 shared library, P vs NP cell 5' (round 1273, ladder J7).
  bottom_sqrt: any function of the residues mod 6 of r weighted input sums (any circuit, of any depth, above a bottom
  layer of r MOD_6 gates with arbitrary weights) cannot compute the second count bit on n >= (r+2)(2r+3) inputs.
  Same proof as AccJzsGates.gates_sqrt (jzs gives two inputs with equal residues and counts 6 apart mod 12).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccJzsGates
namespace LibAccJzsAny
open LibMod (md md_lt)
open LibAccCoverB (sumN sum_add)
open LibAccTernPar (sum_congr)
open LibAccJointZS (md_eq)
open LibAccJzsGates (b2 cut sum_cut sum_cut1 b2_ne six_pos four_pos)

/-- **bottom_sqrt.** Any function F of the residues mod 6 of r weighted input sums (an arbitrary circuit above a layer
    of r MOD_6 gates, of any depth) cannot compute the second count bit on n >= (r+2)(2r+3) inputs. -/
theorem bottom_sqrt (n r : Nat) (w : Nat → Nat → Nat) (F : (Nat → Nat) → Bool)
    (hF : ∀ ρ ρ' : Nat → Nat, (∀ j, j < r → ρ j = ρ' j) → F ρ = F ρ')
    (hc : ∀ x : Nat → Nat, (∀ i, x i ≤ 1) → F (fun j => md 6 (sumN (fun i => w j i * x i) n)) = b2 (sumN x n))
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
  have hcnt : md 4 (sumN (cut N pf) (N + m)) = md 4 (sumN (cut N qf) (N + m) + 2) := by
    rw [sum_cut1, sum_cut1]
    rw [sum_add, ← LibAccF3Greedy.sum_mul_l] at h12
    have e := LibMod.spec 12 (sumN pf N + 11 * sumN qf N)
    rw [h12] at e
    generalize LibMod.dv 12 _ = q at e
    exact md_eq 4 _ _ (3 * sumN qf N) (3 * q + 1) four_pos (by
      rw [show sumN pf N + 4 * (3 * sumN qf N) = (sumN pf N + 11 * sumN qf N) + sumN qf N by lib_nat, e]; lib_nat)
  have := hc (cut N pf) hp1
  rw [hF _ _ hgate, hc (cut N qf) hq1] at this
  exact b2_ne _ _ hcnt this.symm

end LibAccJzsAny

#print axioms LibAccJzsAny.bottom_sqrt
