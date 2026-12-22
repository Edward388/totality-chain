/-
  lib/acc/AccNor3.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 200 (wall W34a, the
  Tardos–Barrington route, step A3): a MOD_3 gate of degree d (value gv0 a Y d on the true set Y) that accepts exactly
  the all-false input on the variables U has |U| ≤ 2d (nor3_deg). By Fermat F = 1 + 2 P^2 ≡ [P ≡ 0] (mod 3), which
  is the indicator of the empty set on the subsets of U; F has cube degree 2d (lib/acc/AccCubeDeg.CD_mul), and the
  indicator of the empty set has even-subset sum 1 and odd-subset sum 0 (ind_sums), against cd_alt.
    ind, sum_zero, ind_map, ind_sums, nor3_deg
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCubeDeg
import lib.acc.AccBBR

namespace LibAccNor3
open LibMod LibAccSubs LibAccDegDSym LibAccCube2 LibAccCubeAlt LibAccCubeDeg

/-- indicator of the empty set. -/
def ind : List Nat → Nat
  | [] => 1
  | _ :: _ => 0

theorem sum_zero : ∀ L : List (List Nat), sumLL (fun _ => 0) L = 0
  | [] => rfl
  | _ :: L => (Nat.zero_add _).trans (sum_zero L)

theorem ind_map (x : Nat) (L : List (List Nat)) : sumLL ind (L.map (List.cons x)) = 0 := by
  rw [sumL_map]; exact sum_zero L

theorem ind_sums : ∀ U : List Nat, sumLL ind (pw2 U).1 = 1 ∧ sumLL ind (pw2 U).2 = 0
  | [] => ⟨rfl, rfl⟩
  | x :: U => by
    constructor
    · show sumLL ind ((pw2 U).1 ++ (pw2 U).2.map (List.cons x)) = 1
      rw [sumL_app, ind_map, (ind_sums U).1]
    · show sumLL ind ((pw2 U).2 ++ (pw2 U).1.map (List.cons x)) = 0
      rw [sumL_app, ind_map, (ind_sums U).2]

/-- **A MOD_3 gate of degree d accepting exactly the all-false input on U has |U| ≤ 2d.** -/
theorem nor3_deg (a : List Nat → Nat) (d : Nat) (U : List Nat) (H0 : md 3 (gv0 a [] d) = 0)
    (H1 : ∀ Y, Y ∈ pw U → Y ≠ [] → md 3 (gv0 a Y d) ≠ 0) : U.length ≤ d + d :=
  match Nat.lt_or_ge (d + d) U.length with
  | Or.inr hge => hge
  | Or.inl hlt => by
    have h3 : 0 < 3 := by decide
    let F : List Nat → Nat := fun Y => 1 + 2 * (gv0 a Y d * gv0 a Y d)
    have hF : CD 3 U (d + d) F :=
      CD_add h3 U (d + d) _ _ (CD_const 3 1 U (d + d))
        (CD_smul h3 2 U (d + d) _ (CD_mul h3 U d d _ _ (CD_gv0 3 U a d) (CD_gv0 3 U a d)))
    have hind : ∀ Y, Y ∈ pw U → md 3 (F Y) = md 3 (ind Y) := by
      intro Y hY
      show md 3 (1 + 2 * (gv0 a Y d * gv0 a Y d)) = md 3 (ind Y)
      rw [LibAccBBR.sq3]
      match Y, hY with
      | [], _ => rw [H0]; rfl
      | y :: Y', hY =>
        have hne := H1 (y :: Y') hY (fun e => nomatch e)
        have hl := md_lt h3 (gv0 a (y :: Y') d)
        generalize md 3 (gv0 a (y :: Y') d) = r at hne hl ⊢
        match r, hne, hl with
        | 0, hne, _ => exact absurd rfl hne
        | 1, _, _ => rfl
        | 2, _, _ => rfl
        | r + 3, _, hl =>
          exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hl))) (Nat.not_succ_le_zero r)
    have alt := cd_alt h3 U (d + d) F hF hlt
    rw [mdsum h3 F ind _ (fun T hT => hind T ((pw2_sub U T).1 hT)),
      mdsum h3 F ind _ (fun T hT => hind T ((pw2_sub U T).2 hT)), (ind_sums U).1, (ind_sums U).2] at alt
    exact Nat.noConfusion alt

end LibAccNor3

#print axioms LibAccNor3.sum_zero
#print axioms LibAccNor3.ind_map
#print axioms LibAccNor3.ind_sums
#print axioms LibAccNor3.nor3_deg
