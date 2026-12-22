/-
  lib/acc/AccSDav6.lean — T46 shared library, P vs NP cell 5' (round 452, wall W60: signed quadratic Davenport mod 6).
  (r+1)^2 vectors of length r over Z_6 (block b = r+1 vectors with indices b(r+1)+t) have a nontrivial signed
  combination that vanishes mod 6 (sdav6): each block gets a mod-2 dependency C b (coefficients 0/1, AccDepModP with
  p = 2), the block sums are even, and a mod-3 dependency d0 of the block sums (p = 3) is turned into signs
  d = 0, 1, 5 (2 -> 5 = -1 mod 6); the total is 0 mod 2 (even blocks) and mod 3 (d = d0 mod 3), hence mod 6. Length
  (r+1)^2 replaces the 6^r of the pigeonhole bound. Helpers: famT (a table of witnesses without choice), natS_app,
  natS_cong (sums of termwise congruent terms), natS_zero.
    famT, natS_app, natS_cong, natS_zero, lt3, sg, sg_val, sg_ne, sg_md3, sdav6
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDepModP
import lib.acc.AccSymBlock
import lib.F2Data
import lib.acc.AccAndMod6
namespace LibAccSDav6
set_option autoImplicit false
open LibMod
open LibAccDepModP (natS dep_modp)

/-- A table of witnesses for the first B indices, without choice. -/
theorem famT {α : Type} (P : Nat → α → Prop) (h : ∀ b, ∃ x, P b x) (x0 : α) :
    ∀ B, ∃ f : Nat → α, ∀ b, b < B → P b (f b)
  | 0 => ⟨fun _ => x0, fun b hb => absurd hb (Nat.not_lt_zero b)⟩
  | B + 1 => match famT P h x0 B, h B with
    | ⟨f, hf⟩, ⟨x, hx⟩ => ⟨fun b => cond (Nat.beq b B) x (f b), fun b hb => by
        match Nat.lt_or_ge b B with
        | Or.inl hl =>
          show P b (cond (Nat.beq b B) x (f b))
          rw [LibAccModFlip.beq_lt b B hl]
          exact hf b hl
        | Or.inr hg =>
          have e : b = B := Nat.le_antisymm (Nat.le_of_lt_succ hb) hg
          rw [e]
          show P B (cond (Nat.beq B B) x (f B))
          rw [LibAccModFlip.beq_self B]
          exact hx⟩

theorem natS_app (f : Nat → Nat) : ∀ l m : List Nat, natS f (l ++ m) = natS f l + natS f m
  | [], m => by show natS f m = 0 + natS f m; rw [Nat.zero_add]
  | a :: l, m => by
    show f a + natS f (l ++ m) = f a + natS f l + natS f m
    rw [natS_app f l m, Nat.add_assoc]

/-- Termwise congruent sums over 0..N-1 are congruent. -/
theorem natS_cong (m : Nat) (hm : 0 < m) (f g : Nat → Nat) : ∀ N, (∀ a, a < N → md m (f a) = md m (g a)) →
    md m (natS f (LibSum.rng N)) = md m (natS g (LibSum.rng N))
  | 0, _ => rfl
  | N + 1, h => by
    show md m (natS f (LibSum.rng N ++ [N])) = md m (natS g (LibSum.rng N ++ [N]))
    rw [natS_app, natS_app, md_add hm, md_add hm (natS g (LibSum.rng N)),
      natS_cong m hm f g N (fun a ha => h a (Nat.lt_succ_of_lt ha))]
    have e1 : natS f [N] = f N := Nat.add_zero (f N)
    have e2 : natS g [N] = g N := Nat.add_zero (g N)
    rw [e1, e2, h N (Nat.lt_succ_self N)]

theorem natS_zero : ∀ l : List Nat, natS (fun _ => 0) l = 0
  | [] => rfl
  | _ :: l => by show 0 + natS (fun _ => 0) l = 0; rw [natS_zero l]

theorem lt3 (v : Nat) (h : v < 3) : v = 0 ∨ v = 1 ∨ v = 2 :=
  match v, h with
  | 0, _ => Or.inl rfl
  | 1, _ => Or.inr (Or.inl rfl)
  | 2, _ => Or.inr (Or.inr rfl)
  | n + 3, h => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 3 n))

/-- The sign map 0, 1, 2 -> 0, 1, 5. -/
def sg (v : Nat) : Nat := cond (Nat.beq v 2) 5 v

theorem sg_val (v : Nat) (h : v < 3) : sg v = 0 ∨ sg v = 1 ∨ sg v = 5 :=
  match v, h with
  | 0, _ => Or.inl rfl
  | 1, _ => Or.inr (Or.inl rfl)
  | 2, _ => Or.inr (Or.inr rfl)
  | n + 3, h => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 3 n))

theorem sg_ne (v : Nat) (h : v < 3) (hv : v ≠ 0) : sg v ≠ 0 :=
  match v, h, hv with
  | 0, _, hv => absurd rfl hv
  | 1, _, _ => by decide
  | 2, _, _ => by decide
  | n + 3, h, _ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 3 n))

theorem sg_md3 (v x : Nat) (h : v < 3) : md 3 (sg v * x) = md 3 (v * x) := by
  rw [← md_mul_l (by decide : 0 < 3), ← md_mul_l (by decide : 0 < 3) v]
  match v, h with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | n + 3, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 3 n))

/-- **Signed quadratic Davenport mod 6.** -/
theorem sdav6 (r : Nat) (A : Nat → Nat → Nat) :
    ∃ C : Nat → Nat → Nat, ∃ d : Nat → Nat,
      (∀ b, b < r + 1 → ∀ t, C b t < 2) ∧ (∀ b, d b = 0 ∨ d b = 1 ∨ d b = 5) ∧
      (∃ b, b < r + 1 ∧ d b ≠ 0 ∧ ∃ t, t < r + 1 ∧ C b t ≠ 0) ∧
      ∀ j, j < r → md 6 (natS (fun b => d b * natS (fun t => C b t * A (b * (r + 1) + t) j) (LibSum.rng (r + 1)))
        (LibSum.rng (r + 1))) = 0 := by
  obtain ⟨C, hC⟩ := famT (fun b (c : Nat → Nat) => (∀ i, c i < 1 + 1) ∧ (∃ i, i < r + 1 ∧ c i ≠ 0) ∧
      ∀ j, j < r → md (1 + 1) (natS (fun i => c i * A (b * (r + 1) + i) j) (LibSum.rng (r + 1))) = 0)
    (fun b => dep_modp 1 (Nat.le_refl 1) LibF2Data.prime1_one r (fun i j => A (b * (r + 1) + i) j)) (fun _ => 0) (r + 1)
  obtain ⟨d0, hd0, ⟨b0, hb0, hnz⟩, hd3⟩ := dep_modp 2 (by decide) LibAccSymBlock.prime1_two r
    (fun b j => natS (fun t => C b t * A (b * (r + 1) + t) j) (LibSum.rng (r + 1)))
  refine ⟨C, fun b => sg (d0 b), fun b hb t => (hC b hb).1 t, fun b => sg_val (d0 b) (hd0 b),
    ⟨b0, hb0, sg_ne (d0 b0) (hd0 b0) hnz, (hC b0 hb0).2.1⟩, ?_⟩
  intro j hj
  apply md_zero_of_dvd (by decide : 0 < 6)
  apply LibAccAndMod6.six
  · have hc := natS_cong 2 (by decide)
      (fun b => sg (d0 b) * natS (fun t => C b t * A (b * (r + 1) + t) j) (LibSum.rng (r + 1))) (fun _ => 0) (r + 1)
      (fun b hb => by
        show md 2 (sg (d0 b) * natS (fun t => C b t * A (b * (r + 1) + t) j) (LibSum.rng (r + 1))) = md 2 0
        rw [← md_mul_r (by decide : 0 < 2), (hC b hb).2.2 j hj, Nat.mul_zero])
    rw [hc, natS_zero]; rfl
  · have hc := natS_cong 3 (by decide)
      (fun b => sg (d0 b) * natS (fun t => C b t * A (b * (r + 1) + t) j) (LibSum.rng (r + 1)))
      (fun b => d0 b * natS (fun t => C b t * A (b * (r + 1) + t) j) (LibSum.rng (r + 1)))
      (r + 1) (fun b _ => sg_md3 (d0 b) _ (hd0 b))
    rw [hc]; exact hd3 j hj

end LibAccSDav6

#print axioms LibAccSDav6.famT
#print axioms LibAccSDav6.natS_app
#print axioms LibAccSDav6.natS_cong
#print axioms LibAccSDav6.natS_zero
#print axioms LibAccSDav6.lt3
#print axioms LibAccSDav6.sg_val
#print axioms LibAccSDav6.sg_ne
#print axioms LibAccSDav6.sg_md3
#print axioms LibAccSDav6.sdav6
