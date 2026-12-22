/-
  lib/acc/AccCubeDeg.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 199 (wall W34a, the
  Tardos–Barrington route, step A2): degree on the Boolean cube modulo m. CD m U d f says that on the subsets of
  U the function f has degree at most d modulo m: splitting off the first element x, f (x :: Y) ≡ f Y + g Y with g
  of degree d − 1 on the rest. The class contains every gate of degree d (CD_gv0), constants, and is closed under
  congruence, sums, scalar multiples, degree lifting and products, where degrees add (CD_mul — one induction on
  U, no double recursion). For such f with d < |U| the even-subset and odd-subset sums agree modulo m (cd_alt).
    pw_l, pw_r, pw2_sub, mdsum, CD, CD_congr, CD_const, CD_add, CD_mono, CD_smul, mul_step, CD_mul, CD_gv0, cd_alt
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCubeAlt

namespace LibAccCubeDeg
open LibMod LibAccSubs LibAccDegDSym LibAccCube2 LibAccCubeAlt

theorem pw_l {x : Nat} {U Y : List Nat} (h : Y ∈ pw U) : Y ∈ pw (x :: U) := mem_app_l Y _ _ h

theorem pw_r {x : Nat} {U Y : List Nat} (h : Y ∈ pw U) : (x :: Y) ∈ pw (x :: U) :=
  mem_app_r _ _ _ (mem_map_of Y _ h)

theorem pw2_sub : ∀ (U Y : List Nat), (Y ∈ (pw2 U).1 → Y ∈ pw U) ∧ (Y ∈ (pw2 U).2 → Y ∈ pw U)
  | [], Y => ⟨fun h => h, fun h => nomatch h⟩
  | x :: U, Y => by
    constructor
    · intro h
      match mem_app_or Y _ _ h with
      | Or.inl h1 => exact pw_l ((pw2_sub U Y).1 h1)
      | Or.inr h2 =>
        obtain ⟨T, e, hT⟩ := mem_map_cons x Y _ h2
        rw [e]; exact pw_r ((pw2_sub U T).2 hT)
    · intro h
      match mem_app_or Y _ _ h with
      | Or.inl h1 => exact pw_l ((pw2_sub U Y).2 h1)
      | Or.inr h2 =>
        obtain ⟨T, e, hT⟩ := mem_map_cons x Y _ h2
        rw [e]; exact pw_r ((pw2_sub U T).1 hT)

theorem mdsum {m : Nat} (hm : 0 < m) (f g : List Nat → Nat) : ∀ A : List (List Nat),
    (∀ T, T ∈ A → md m (f T) = md m (g T)) → md m (sumLL f A) = md m (sumLL g A)
  | [], _ => rfl
  | T :: A, h => by
    show md m (f T + sumLL f A) = md m (g T + sumLL g A)
    rw [md_add hm, h T (List.Mem.head _), mdsum hm f g A (fun U hU => h U (List.Mem.tail _ hU)), ← md_add hm]

/-- degree at most d modulo m on the subsets of U. -/
def CD (m : Nat) : List Nat → Nat → (List Nat → Nat) → Prop
  | [], _, _ => True
  | x :: U, 0, f => CD m U 0 f ∧ ∀ Y, Y ∈ pw U → md m (f (x :: Y)) = md m (f Y)
  | x :: U, d + 1, f => CD m U (d + 1) f ∧
      ∃ g : List Nat → Nat, CD m U d g ∧ ∀ Y, Y ∈ pw U → md m (f (x :: Y)) = md m (f Y + g Y)

theorem CD_congr {m : Nat} (hm : 0 < m) : ∀ (U : List Nat) (d : Nat) (f f' : List Nat → Nat),
    (∀ Y, Y ∈ pw U → md m (f Y) = md m (f' Y)) → CD m U d f → CD m U d f'
  | [], _, _, _, _, _ => trivial
  | x :: U, 0, f, f', e, h => by
    obtain ⟨h1, h2⟩ := h
    refine ⟨CD_congr hm U 0 f f' (fun Y hY => e Y (pw_l hY)) h1, fun Y hY => ?_⟩
    rw [← e (x :: Y) (pw_r hY), ← e Y (pw_l hY)]; exact h2 Y hY
  | x :: U, d + 1, f, f', e, h => by
    obtain ⟨h1, g, hg, h2⟩ := h
    refine ⟨CD_congr hm U (d + 1) f f' (fun Y hY => e Y (pw_l hY)) h1, g, hg, fun Y hY => ?_⟩
    rw [← e (x :: Y) (pw_r hY), h2 Y hY, md_add hm, e Y (pw_l hY), ← md_add hm]

theorem CD_const (m k : Nat) : ∀ (U : List Nat) (d : Nat), CD m U d (fun _ => k)
  | [], _ => trivial
  | _ :: U, 0 => ⟨CD_const m k U 0, fun _ _ => rfl⟩
  | _ :: U, d + 1 => ⟨CD_const m k U (d + 1), fun _ => 0, CD_const m 0 U d, fun _ _ => rfl⟩

theorem CD_add {m : Nat} (hm : 0 < m) : ∀ (U : List Nat) (d : Nat) (f h : List Nat → Nat),
    CD m U d f → CD m U d h → CD m U d (fun Y => f Y + h Y)
  | [], _, _, _, _, _ => trivial
  | x :: U, 0, f, h, hf, hh => by
    obtain ⟨f1, f2⟩ := hf
    obtain ⟨h1, h2⟩ := hh
    refine ⟨CD_add hm U 0 f h f1 h1, fun Y hY => ?_⟩
    show md m (f (x :: Y) + h (x :: Y)) = md m (f Y + h Y)
    rw [md_add hm, f2 Y hY, h2 Y hY, ← md_add hm]
  | x :: U, d + 1, f, h, hf, hh => by
    obtain ⟨f1, g1, hg1, f2⟩ := hf
    obtain ⟨h1, g2, hg2, h2⟩ := hh
    refine ⟨CD_add hm U (d + 1) f h f1 h1, fun Y => g1 Y + g2 Y, CD_add hm U d g1 g2 hg1 hg2, fun Y hY => ?_⟩
    show md m (f (x :: Y) + h (x :: Y)) = md m (f Y + h Y + (g1 Y + g2 Y))
    rw [md_add hm, f2 Y hY, h2 Y hY, ← md_add hm]
    exact congrArg (md m) (by generalize f Y = p; generalize h Y = q; generalize g1 Y = r; generalize g2 Y = s; lib_nat)

theorem CD_mono {m : Nat} (hm : 0 < m) : ∀ (U : List Nat) (d : Nat) (f : List Nat → Nat), CD m U d f → CD m U (d + 1) f
  | [], _, _, _ => trivial
  | x :: U, 0, f, hf => by
    obtain ⟨f1, f2⟩ := hf
    exact ⟨CD_mono hm U 0 f f1, fun _ => 0, CD_const m 0 U 0, fun Y hY => (f2 Y hY).trans (congrArg (md m) (Nat.add_zero _).symm)⟩
  | x :: U, d + 1, f, hf => by
    obtain ⟨f1, g, hg, f2⟩ := hf
    exact ⟨CD_mono hm U (d + 1) f f1, g, CD_mono hm U d g hg, f2⟩

theorem CD_smul {m : Nat} (hm : 0 < m) (c : Nat) : ∀ (U : List Nat) (d : Nat) (f : List Nat → Nat),
    CD m U d f → CD m U d (fun Y => c * f Y)
  | [], _, _, _ => trivial
  | x :: U, 0, f, hf => by
    obtain ⟨f1, f2⟩ := hf
    refine ⟨CD_smul hm c U 0 f f1, fun Y hY => ?_⟩
    show md m (c * f (x :: Y)) = md m (c * f Y)
    rw [← md_mul_r hm, f2 Y hY, md_mul_r hm]
  | x :: U, d + 1, f, hf => by
    obtain ⟨f1, g, hg, f2⟩ := hf
    refine ⟨CD_smul hm c U (d + 1) f f1, fun Y => c * g Y, CD_smul hm c U d g hg, fun Y hY => ?_⟩
    show md m (c * f (x :: Y)) = md m (c * f Y + c * g Y)
    rw [← md_mul_r hm, f2 Y hY, md_mul_r hm, Nat.left_distrib]

theorem mul_step {m : Nat} (hm : 0 < m) (A B a b : Nat) (ha : md m A = md m a) (hb : md m B = md m b) :
    md m (A * B) = md m (a * b) := by
  rw [md_mul hm, ha, hb, ← md_mul hm]

/-- **Products: degrees add.** -/
theorem CD_mul {m : Nat} (hm : 0 < m) : ∀ (U : List Nat) (d e : Nat) (f h : List Nat → Nat),
    CD m U d f → CD m U e h → CD m U (d + e) (fun Y => f Y * h Y)
  | [], _, _, _, _, _, _ => trivial
  | x :: U, 0, 0, f, h, hf, hh => by
    obtain ⟨f1, f2⟩ := hf
    obtain ⟨h1, h2⟩ := hh
    exact ⟨CD_mul hm U 0 0 f h f1 h1, fun Y hY => mul_step hm _ _ _ _ (f2 Y hY) (h2 Y hY)⟩
  | x :: U, 0, e + 1, f, h, hf, hh => by
    obtain ⟨f1, f2⟩ := hf
    obtain ⟨h1, k, hk, h2⟩ := hh
    refine ⟨CD_mul hm U 0 (e + 1) f h f1 h1, fun Y => f Y * k Y, CD_mul hm U 0 e f k f1 hk, fun Y hY => ?_⟩
    show md m (f (x :: Y) * h (x :: Y)) = md m (f Y * h Y + f Y * k Y)
    rw [mul_step hm _ _ _ _ (f2 Y hY) (h2 Y hY), Nat.left_distrib]
  | x :: U, d + 1, 0, f, h, hf, hh => by
    obtain ⟨f1, g, hg, f2⟩ := hf
    obtain ⟨h1, h2⟩ := hh
    refine ⟨CD_mul hm U (d + 1) 0 f h f1 h1, fun Y => g Y * h Y, CD_mul hm U d 0 g h hg h1, fun Y hY => ?_⟩
    show md m (f (x :: Y) * h (x :: Y)) = md m (f Y * h Y + g Y * h Y)
    rw [mul_step hm _ _ _ _ (f2 Y hY) (h2 Y hY)]
    exact congrArg (md m) (by generalize f Y = p; generalize g Y = q; generalize h Y = r; lib_nat)
  | x :: U, d + 1, e + 1, f, h, hf, hh => by
    obtain ⟨f1, g, hg, f2⟩ := hf
    obtain ⟨h1, k, hk, h2⟩ := hh
    have hh' : CD m U (e + 1) (fun Y => h Y + k Y) := CD_add hm U (e + 1) h k h1 (CD_mono hm U e k hk)
    have t1 : CD m U (d + (e + 1)) (fun Y => g Y * (h Y + k Y)) := CD_mul hm U d (e + 1) g _ hg hh'
    have t2 : CD m U (d + 1 + e) (fun Y => f Y * k Y) := CD_mul hm U (d + 1) e f k f1 hk
    have eq : d + (e + 1) = d + 1 + e := (Nat.succ_add d e).symm
    refine ⟨CD_mul hm U (d + 1) (e + 1) f h f1 h1, fun Y => g Y * (h Y + k Y) + f Y * k Y,
      CD_add hm U (d + 1 + e) _ _ (eq ▸ t1) t2, fun Y hY => ?_⟩
    show md m (f (x :: Y) * h (x :: Y)) = md m (f Y * h Y + (g Y * (h Y + k Y) + f Y * k Y))
    rw [mul_step hm _ _ _ _ (f2 Y hY) (h2 Y hY)]
    exact congrArg (md m) (by generalize f Y = p; generalize g Y = q; generalize h Y = r; generalize k Y = s; lib_nat)

/-- **Every gate of degree d has cube degree d.** -/
theorem CD_gv0 (m : Nat) : ∀ (U : List Nat) (a : List Nat → Nat) (d : Nat), CD m U d (fun Y => gv0 a Y d)
  | [], _, _ => trivial
  | x :: U, a, 0 => ⟨CD_gv0 m U a 0, fun Y _ => congrArg (md m) (gv0_zero_cons a x Y)⟩
  | x :: U, a, d + 1 => ⟨CD_gv0 m U a (d + 1), fun Y => gv0 (fun T => a (x :: T)) Y d,
      CD_gv0 m U (fun T => a (x :: T)) d, fun Y _ => congrArg (md m) (gv0_cons a x Y d)⟩

/-- **Alternating identity modulo m for cube degree below |U|.** -/
theorem cd_alt {m : Nat} (hm : 0 < m) : ∀ (U : List Nat) (d : Nat) (f : List Nat → Nat), CD m U d f → d < U.length →
    md m (sumLL f (pw2 U).1) = md m (sumLL f (pw2 U).2)
  | [], d, _, _, h => absurd h (Nat.not_lt_zero d)
  | x :: U, 0, f, hf, _ => by
    obtain ⟨_, f2⟩ := hf
    show md m (sumLL f ((pw2 U).1 ++ (pw2 U).2.map (List.cons x))) = md m (sumLL f ((pw2 U).2 ++ (pw2 U).1.map (List.cons x)))
    rw [sumL_app, sumL_map, sumL_app, sumL_map, md_add hm,
      mdsum hm (fun T => f (x :: T)) f _ (fun T hT => f2 T ((pw2_sub U T).2 hT)), ← md_add hm, md_add hm (sumLL f (pw2 U).2),
      mdsum hm (fun T => f (x :: T)) f _ (fun T hT => f2 T ((pw2_sub U T).1 hT)), ← md_add hm]
    exact congrArg (md m) (Nat.add_comm _ _)
  | x :: U, d + 1, f, hf, hl => by
    obtain ⟨_, g, hg, f2⟩ := hf
    have ih := cd_alt hm U d g hg (Nat.lt_of_succ_lt_succ hl)
    show md m (sumLL f ((pw2 U).1 ++ (pw2 U).2.map (List.cons x))) = md m (sumLL f ((pw2 U).2 ++ (pw2 U).1.map (List.cons x)))
    rw [sumL_app, sumL_map, sumL_app, sumL_map, md_add hm,
      mdsum hm (fun T => f (x :: T)) (fun T => f T + g T) _ (fun T hT => f2 T ((pw2_sub U T).2 hT)), sumL_add,
      ← md_add hm, md_add hm (sumLL f (pw2 U).2),
      mdsum hm (fun T => f (x :: T)) (fun T => f T + g T) _ (fun T hT => f2 T ((pw2_sub U T).1 hT)), sumL_add,
      ← md_add hm]
    have e1 : sumLL f (pw2 U).1 + (sumLL f (pw2 U).2 + sumLL g (pw2 U).2)
        = (sumLL f (pw2 U).1 + sumLL f (pw2 U).2) + sumLL g (pw2 U).2 := by
      generalize sumLL f (pw2 U).1 = p; generalize sumLL f (pw2 U).2 = q; generalize sumLL g (pw2 U).2 = r; lib_nat
    have e2 : sumLL f (pw2 U).2 + (sumLL f (pw2 U).1 + sumLL g (pw2 U).1)
        = (sumLL f (pw2 U).1 + sumLL f (pw2 U).2) + sumLL g (pw2 U).1 := by
      generalize sumLL f (pw2 U).1 = p; generalize sumLL f (pw2 U).2 = q; generalize sumLL g (pw2 U).1 = r; lib_nat
    rw [e1, e2, md_add hm _ (sumLL g (pw2 U).2), ← ih, ← md_add hm]

end LibAccCubeDeg

#print axioms LibAccCubeDeg.pw_l
#print axioms LibAccCubeDeg.pw_r
#print axioms LibAccCubeDeg.pw2_sub
#print axioms LibAccCubeDeg.mdsum
#print axioms LibAccCubeDeg.CD_congr
#print axioms LibAccCubeDeg.CD_const
#print axioms LibAccCubeDeg.CD_add
#print axioms LibAccCubeDeg.CD_mono
#print axioms LibAccCubeDeg.CD_smul
#print axioms LibAccCubeDeg.mul_step
#print axioms LibAccCubeDeg.CD_mul
#print axioms LibAccCubeDeg.CD_gv0
#print axioms LibAccCubeDeg.cd_alt
