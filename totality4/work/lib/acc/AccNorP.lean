/-
  lib/acc/AccNorP.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 207 (wall W34a for every
  prime): for a prime p = k + 1, a function of cube degree d modulo p (lib/acc/AccCubeDeg) that vanishes modulo p
  exactly at the empty set of U has |U| ≤ (p − 1)·d (norp_cd). By Fermat (lib/ASigPrimeExp.fermat_md),
  F = 1 + k·P^k ≡ [P ≡ 0] (mod p); F has cube degree k·d (CD_pow), and the empty-set indicator breaks the
  alternating identity. For p = 3 this is lib/acc/AccNor3; for p = 2 it reproves AccCube2.or2_deg.
    CD_pow, pow_zero_md, norp_cd, norp_gate
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNor3
import lib.ASigPrimeExp

namespace LibAccNorP
open LibMod LibAccSubs LibAccDegDSym LibAccCube2 LibAccCubeAlt LibAccCubeDeg LibAccNor3

theorem CD_pow {m : Nat} (hm : 0 < m) (U : List Nat) (d : Nat) (P : List Nat → Nat) (hP : CD m U d P) :
    ∀ e, CD m U (e * d) (fun Y => P Y ^ e)
  | 0 => CD_const m 1 U _
  | e + 1 => by
    have t := CD_mul hm U (e * d) d (fun Y => P Y ^ e) P (CD_pow hm U d P hP e) hP
    have eq : e * d + d = (e + 1) * d := (Nat.succ_mul e d).symm
    exact eq ▸ t

theorem pow_zero_md {m : Nat} (hm : 0 < m) (x : Nat) (hx : md m x = 0) : ∀ e, md m (x ^ (e + 1)) = 0
  | 0 => by show md m (1 * x) = 0; rw [Nat.one_mul]; exact hx
  | e + 1 => by
    show md m (x ^ (e + 1) * x) = 0
    rw [md_mul hm, pow_zero_md hm x hx e, Nat.zero_mul]; exact md_of_lt hm hm

/-- **The MOD_p bound for every function of cube degree d.** -/
theorem norp_cd (k : Nat) (hk : 1 ≤ k) (hp : LibZp.Prime1 k) (P : List Nat → Nat) (d : Nat) (U : List Nat)
    (hP : CD (k + 1) U d P) (H0 : md (k + 1) (P []) = 0)
    (H1 : ∀ Y, Y ∈ pw U → Y ≠ [] → md (k + 1) (P Y) ≠ 0) : U.length ≤ k * d :=
  match Nat.lt_or_ge (k * d) U.length with
  | Or.inr hge => hge
  | Or.inl hlt => by
    have hm : 0 < k + 1 := Nat.succ_pos k
    let F : List Nat → Nat := fun Y => 1 + k * P Y ^ k
    have hF : CD (k + 1) U (k * d) F :=
      CD_add hm U (k * d) _ _ (CD_const (k + 1) 1 U _) (CD_smul hm k U (k * d) _ (CD_pow hm U d P hP k))
    have hind : ∀ Y, Y ∈ pw U → md (k + 1) (F Y) = md (k + 1) (ind Y) := by
      intro Y hY
      show md (k + 1) (1 + k * P Y ^ k) = md (k + 1) (ind Y)
      match Y, hY with
      | [], _ =>
        have hz : md (k + 1) (P [] ^ k) = 0 := by
          match k, hk with
          | j + 1, _ => exact pow_zero_md (Nat.succ_pos (j + 1)) (P []) H0 j
        have t : md (k + 1) (k * P [] ^ k) = 0 := by
          rw [← md_mul_r hm, hz, Nat.mul_zero]; exact md_of_lt hm hm
        rw [md_add hm, t, md_add_l hm]; rfl
      | y :: Y', hY =>
        have hne := H1 (y :: Y') hY (fun e => nomatch e)
        have t : md (k + 1) (k * P (y :: Y') ^ k) = md (k + 1) k := by
          rw [← md_mul_r hm, LibASigPrimeExp.fermat_md hk hp hne, Nat.mul_one]
        rw [md_add hm, t, ← md_add hm, (md_unique hm (show 1 + k = (k + 1) * 1 + 0 by lib_nat)).1]
        exact (md_of_lt hm hm).symm
    have alt := cd_alt hm U (k * d) F hF hlt
    rw [mdsum hm F ind _ (fun T hT => hind T ((pw2_sub U T).1 hT)),
      mdsum hm F ind _ (fun T hT => hind T ((pw2_sub U T).2 hT)), (ind_sums U).1, (ind_sums U).2,
      md_of_lt hm (Nat.succ_lt_succ (Nat.lt_of_lt_of_le (Nat.zero_lt_one) hk)), md_of_lt hm hm] at alt
    exact Nat.noConfusion alt

/-- **A MOD_p gate of degree d accepting exactly the all-false input on U has |U| ≤ (p − 1)·d.** -/
theorem norp_gate (k : Nat) (hk : 1 ≤ k) (hp : LibZp.Prime1 k) (a : List Nat → Nat) (d : Nat) (U : List Nat)
    (H0 : md (k + 1) (gv0 a [] d) = 0) (H1 : ∀ Y, Y ∈ pw U → Y ≠ [] → md (k + 1) (gv0 a Y d) ≠ 0) : U.length ≤ k * d :=
  norp_cd k hk hp (fun Y => gv0 a Y d) d U (CD_gv0 (k + 1) U a d) H0 H1

end LibAccNorP

#print axioms LibAccNorP.CD_pow
#print axioms LibAccNorP.pow_zero_md
#print axioms LibAccNorP.norp_cd
#print axioms LibAccNorP.norp_gate
