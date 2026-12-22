/-
  lib/acc/AccCubeProj.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 201 (wall W34a, the
  Tardos–Barrington route, step B tool): identifying variables in blocks keeps the cube degree. If f has cube degree
  d modulo m on B ++ V, adding the whole block B changes f by a function of degree d − 1 on V (blk_diff); so for
  blocks Bf i the projected function S ↦ f (B_{i1} ++ … ++ B_{ir}) has cube degree d on the block names
  (CD_proj). The MOD_3 bound holds for every function of cube degree d (nor3_cd: P ≡ 0 only at the empty set ⇒
  |U| ≤ 2d), hence for every block projection of a gate.
    pw_app, pw_pre, CD_drop, blk0, blk_diff, un, un_pw, CD_proj, nor3_cd
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNor3

namespace LibAccCubeProj
open LibMod LibAccSubs LibAccDegDSym LibAccCube2 LibAccCubeAlt LibAccCubeDeg LibAccNor3

theorem pw_app : ∀ (B V Y : List Nat), Y ∈ pw V → (B ++ Y) ∈ pw (B ++ V)
  | [], _, _, h => h
  | _ :: B, V, Y, h => pw_r (pw_app B V Y h)

theorem pw_pre : ∀ (B V Y : List Nat), Y ∈ pw V → Y ∈ pw (B ++ V)
  | [], _, _, h => h
  | _ :: B, V, Y, h => pw_l (pw_pre B V Y h)

theorem CD_drop {m : Nat} : ∀ (B V : List Nat) (d : Nat) (f : List Nat → Nat), CD m (B ++ V) d f → CD m V d f
  | [], _, _, _, h => h
  | _ :: B, V, 0, f, h => CD_drop B V 0 f h.1
  | _ :: B, V, d + 1, f, h => CD_drop B V (d + 1) f h.1

theorem blk0 {m : Nat} : ∀ (B V : List Nat) (f : List Nat → Nat), CD m (B ++ V) 0 f →
    ∀ Y, Y ∈ pw V → md m (f (B ++ Y)) = md m (f Y)
  | [], _, _, _, _, _ => rfl
  | _ :: B, V, f, h, Y, hY => (h.2 (B ++ Y) (pw_app B V Y hY)).trans (blk0 B V f h.1 Y hY)

/-- **Adding a whole block lowers the degree of the change.** -/
theorem blk_diff {m : Nat} (hm : 0 < m) : ∀ (B V : List Nat) (d : Nat) (f : List Nat → Nat), CD m (B ++ V) (d + 1) f →
    ∃ g : List Nat → Nat, CD m V d g ∧ ∀ Y, Y ∈ pw V → md m (f (B ++ Y)) = md m (f Y + g Y)
  | [], V, d, f, _ => ⟨fun _ => 0, CD_const m 0 V d, fun Y _ => congrArg (md m) (Nat.add_zero (f Y)).symm⟩
  | b :: B, V, d, f, h => by
    obtain ⟨h1, g1, hg1, h2⟩ := h
    obtain ⟨g2, hg2, e2⟩ := blk_diff hm B V d f h1
    have hg1V : CD m V d g1 := CD_drop B V d g1 hg1
    match d, hg1 with
    | 0, hg1 =>
      have c0 : ∀ Y, Y ∈ pw V → md m (g1 (B ++ Y)) = md m (g1 Y) := blk0 B V g1 hg1
      refine ⟨fun Y => g2 Y + g1 Y, CD_add hm V 0 g2 g1 hg2 hg1V, fun Y hY => ?_⟩
      show md m (f (b :: (B ++ Y))) = md m (f Y + (g2 Y + g1 Y))
      rw [h2 (B ++ Y) (pw_app B V Y hY), md_add hm, e2 Y hY, c0 Y hY, ← md_add hm, Nat.add_assoc]
    | d + 1, hg1 =>
      obtain ⟨g3, hg3, e3⟩ := blk_diff hm B V d g1 hg1
      refine ⟨fun Y => g2 Y + (g1 Y + g3 Y), CD_add hm V (d + 1) g2 _ hg2 (CD_add hm V (d + 1) g1 g3 hg1V (CD_mono hm V d g3 hg3)),
        fun Y hY => ?_⟩
      show md m (f (b :: (B ++ Y))) = md m (f Y + (g2 Y + (g1 Y + g3 Y)))
      rw [h2 (B ++ Y) (pw_app B V Y hY), md_add hm, e2 Y hY, e3 Y hY, ← md_add hm]
      exact congrArg (md m) (by generalize f Y = p; generalize g1 Y = q; generalize g2 Y = r; generalize g3 Y = s; lib_nat)

/-- the union of the blocks named in S. -/
def un (Bf : Nat → List Nat) : List Nat → List Nat
  | [] => []
  | i :: S => Bf i ++ un Bf S

theorem un_pw (Bf : Nat → List Nat) : ∀ (N S : List Nat), S ∈ pw N → un Bf S ∈ pw (un Bf N)
  | [], S, h => by
    have e : S = [] := match S, h with
      | [], _ => rfl
      | _ :: _, h => nomatch h
    rw [e]; exact List.Mem.head _
  | i :: N, S, h => by
    match mem_app_or S _ _ h with
    | Or.inl h1 =>
      exact pw_pre (Bf i) (un Bf N) (un Bf S) (un_pw Bf N S h1)
    | Or.inr h2 =>
      obtain ⟨T, e, hT⟩ := mem_map_cons i S _ h2
      rw [e]
      exact pw_app (Bf i) (un Bf N) (un Bf T) (un_pw Bf N T hT)

/-- **Block projection keeps the cube degree.** -/
theorem CD_proj {m : Nat} (hm : 0 < m) (Bf : Nat → List Nat) : ∀ (N : List Nat) (d : Nat) (f : List Nat → Nat),
    CD m (un Bf N) d f → CD m N d (fun S => f (un Bf S))
  | [], _, _, _ => trivial
  | i :: N, 0, f, h =>
    ⟨CD_proj hm Bf N 0 f (CD_drop (Bf i) (un Bf N) 0 f h),
      fun S hS => blk0 (Bf i) (un Bf N) f h (un Bf S) (un_pw Bf N S hS)⟩
  | i :: N, d + 1, f, h => by
    have hV : CD m (un Bf N) (d + 1) f := CD_drop (Bf i) (un Bf N) (d + 1) f h
    obtain ⟨g, hg, eg⟩ := blk_diff hm (Bf i) (un Bf N) d f h
    exact ⟨CD_proj hm Bf N (d + 1) f hV, fun S => g (un Bf S), CD_proj hm Bf N d g hg,
      fun S hS => eg (un Bf S) (un_pw Bf N S hS)⟩

/-- **The MOD_3 bound for every function of cube degree d.** -/
theorem nor3_cd (P : List Nat → Nat) (d : Nat) (U : List Nat) (hP : CD 3 U d P) (H0 : md 3 (P []) = 0)
    (H1 : ∀ Y, Y ∈ pw U → Y ≠ [] → md 3 (P Y) ≠ 0) : U.length ≤ d + d :=
  match Nat.lt_or_ge (d + d) U.length with
  | Or.inr hge => hge
  | Or.inl hlt => by
    have h3 : 0 < 3 := by decide
    let F : List Nat → Nat := fun Y => 1 + 2 * (P Y * P Y)
    have hF : CD 3 U (d + d) F :=
      CD_add h3 U (d + d) _ _ (CD_const 3 1 U (d + d)) (CD_smul h3 2 U (d + d) _ (CD_mul h3 U d d P P hP hP))
    have hind : ∀ Y, Y ∈ pw U → md 3 (F Y) = md 3 (ind Y) := by
      intro Y hY
      show md 3 (1 + 2 * (P Y * P Y)) = md 3 (ind Y)
      rw [LibAccBBR.sq3]
      match Y, hY with
      | [], _ => rw [H0]; rfl
      | y :: Y', hY =>
        have hne := H1 (y :: Y') hY (fun e => nomatch e)
        have hl := md_lt h3 (P (y :: Y'))
        generalize md 3 (P (y :: Y')) = r at hne hl ⊢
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

end LibAccCubeProj

#print axioms LibAccCubeProj.pw_app
#print axioms LibAccCubeProj.pw_pre
#print axioms LibAccCubeProj.CD_drop
#print axioms LibAccCubeProj.blk0
#print axioms LibAccCubeProj.blk_diff
#print axioms LibAccCubeProj.un_pw
#print axioms LibAccCubeProj.CD_proj
#print axioms LibAccCubeProj.nor3_cd
