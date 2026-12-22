import lib.acc.AccDepFan
/-
  lib/acc/AccDepPick.lean — T46 shared library, P vs NP cell 5' (round 423, wall W60: choosing D). With
  D = ⌊2θW/n⌋ (dv), the hypothesis 2θW ≤ (D+1)n of TrF always holds (dv_up), so each layer step of AccDepFan
  becomes unconditional: pickF gives K0 with n ≤ 2(⌊2θW/n⌋+1)(6uK0+6u) and the next TrF. dep3_pick: for a
  depth-3 MOD_6 circuit (one middle layer) computing MOD_q whose bottom gates have fan-in ≤ θ and whose middle
  gates have fan-in ≤ θ', there is K0 with n ≤ 2(⌊2θW_b/n⌋+1)(6uK0+6u) and, if K0 > 0, the depth-2 bound
  2K0J ≤ c W_m + K0 for all J with c 2^J ≤ K0 (c = 8(12+2Q)).
    dv_up, pickF, dep3_pick
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccDepPick
open LibMod (md dv spec md_lt)
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum)
open LibAccHashAvg (cX)
open LibAccDep2Wire (Ns)
open LibAccDep3Red (bv)
open LibAccDep3Wire (Nm)
open LibAccDepGen (Lay outT)
open LibAccDepInd (rb)
open LibAccDepFan (TrF dep_indF)

theorem dv_up (n a : Nat) (hn : 0 < n) : a ≤ (dv n a + 1) * n := by
  have e := spec n a
  have l := md_lt hn a
  have h2 : n * dv n a + md n a ≤ n * dv n a + n := Nat.add_le_add_left (Nat.le_of_lt l) _
  refine Nat.le_trans (Nat.le_of_eq e) (Nat.le_trans h2 (Nat.le_of_eq ?_))
  generalize dv n a = d
  lib_nat

/-- **A layer step with D chosen.** -/
theorem pickF (c u R r n W θ : Nat) (w h : Nat → Nat → Nat) (L : List Lay) (hn : 0 < n)
    (H : TrF c u ((R, w, h) :: L) r n W θ) :
    ∃ K0, n ≤ 2 * ((dv n (2 * (θ * W)) + 1) * (K0 * (6 * u) + 6 * u)) ∧
      (0 < K0 → ∀ θ', (∀ i, i < rb L r → cX (Nm (w i)) R ≤ θ') →
        TrF c u L r K0 (gsum (fun i => cX (Nm (w i)) R) (rb L r)) θ') :=
  H (dv n (2 * (θ * W))) (dv_up n _ hn)

/-- **Depth 3, bounded fan-in, D chosen.** -/
theorem dep3_pick (Q : Nat) (h6 : md (Q + 1) 6 ≠ 0) (u r n R θ θ' : Nat) (ab hb w h : Nat → Nat → Nat) (T : Nat → Bool)
    (hu0 : 0 < u) (hu : md (Q + 1) (6 * u) = md (Q + 1) 1) (hn : 0 < n)
    (hc : ∀ x, outT T r [(R, w, h)] (fun t => bv n ab hb t x) = Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0)
    (hf : ∀ t, t < R → cX (Ns ab t) n ≤ θ) (hf' : ∀ i, i < r → cX (Nm (w i)) R ≤ θ') :
    ∃ K0, n ≤ 2 * ((dv n (2 * (θ * gsum (fun t => cX (Ns ab t) n) R)) + 1) * (K0 * (6 * u) + 6 * u)) ∧
      (0 < K0 → ∀ J, 8 * (12 + 2 * Q) * 2 ^ J ≤ K0 →
        2 * K0 * J ≤ 8 * (12 + 2 * Q) * gsum (fun i => cX (Nm (w i)) R) r + K0) :=
  match pickF _ u R r n _ θ w h [] hn (dep_indF Q h6 u r T hu0 hu [(R, w, h)] n θ ab hb hc hf) with
  | ⟨K0, h1, h2⟩ => ⟨K0, h1, fun hp => h2 hp θ' hf'⟩

end LibAccDepPick

#print axioms LibAccDepPick.dv_up
#print axioms LibAccDepPick.pickF
#print axioms LibAccDepPick.dep3_pick
