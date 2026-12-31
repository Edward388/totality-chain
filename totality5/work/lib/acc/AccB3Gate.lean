/-
  lib/acc/AccB3Gate.lean — T46 shared library, P vs NP cell 5' (round 964, W66quad Q2). **One MOD_6 gate separates
  few (quadruple, beta) pairs.** For four distinct zero positions q = {x, y, w, u} (Jb4 of AccB3Nz) and Fourier index
  j in {1, 2}, the number of beta keeping a gate with weights below 6 alive satisfies
  sv * 2^N3 <= 2^n (2 + N3) 16 E4 (quad_pt), where N3 counts the inputs with weight not 0 mod 3 and E4 is 1 only when
  all four slots carry a nonzero weight and at least three are not 0 mod 3 (otherwise the gate is dead: kill1, kill2,
  dead_E). Summing over all ordered distinct quadruples (E4_sum = 4 N3^3 S, poly75: N^3 (N + 2) <= 75 2^N):
  SV4 <= 4800 S 2^n (gate4), and SV4 = 0 for j = 0 (gate4_j0). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSurvQ
import lib.acc.AccSurvGate
import lib.acc.AccW66Final
namespace LibAccB3Gate
set_option autoImplicit false
open LibAccF4
open LibAccM6Lf (oddN)
open LibAccHashCnt (ind)
open LibAccDep2Sep (gsum)
open LibAccSurvQ
open LibAccSurvGate (nz3 N3 half_tab forced_tab)
open LibAccW65Sum (gs_pos)

theorem kap_in (a : Nat → Nat) (j : Nat) (q : Nat → Bool) (i : Nat) (b : Bool) (h : q i = true) :
    kap a j q i b = beqF (pw 0) (pw (2 * j * a i)) := by
  show beqF (pw (cond (q i) 0 (cond b 2 1))) (pw (2 * j * a i)) = _
  rw [h]; rfl

theorem kap_out (a : Nat → Nat) (j : Nat) (q : Nat → Bool) (i : Nat) (b : Bool) (h : q i = false) :
    kap a j q i b = beqF (pw (cond b 2 1)) (pw (2 * j * a i)) := by
  show beqF (pw (cond (q i) 0 (cond b 2 1))) (pw (2 * j * a i)) = _
  rw [h]; rfl

theorem n3_pt (a : Nat → Nat) (ha : ∀ i, a i < 6) (j : Nat) (hj : j = 1 ∨ j = 2) (q : Nat → Bool) (i : Nat) :
    ind (nz3 (a i)) ≤ ind (half a j q i) + ind (q i) := by
  cases hq : q i
  · show ind (nz3 (a i)) ≤ ind (xor (kap a j q i false) (kap a j q i true)) + 0
    rw [kap_out a j q i false hq, kap_out a j q i true hq]
    show ind (nz3 (a i)) ≤ ind (xor (beqF (pw 1) (pw (2 * j * a i))) (beqF (pw 2) (pw (2 * j * a i)))) + 0
    rw [half_tab j (a i) hj (ha i)]; exact Nat.le_refl _
  · show _ ≤ _ + 1
    exact Nat.le_trans (LibAccW66Cube.ind_le1 _) (Nat.le_add_left 1 _)

theorem n3_le (a : Nat → Nat) (ha : ∀ i, a i < 6) (j : Nat) (hj : j = 1 ∨ j = 2) (q : Nat → Bool) (n : Nat) :
    N3 a n ≤ Hc a j q n + gsum (fun i => ind (q i)) n := by
  unfold N3 Hc
  rw [← LibAccW66Cube.gs_add]
  exact LibAccW66Cube.gs_le2 _ _ n (fun i _ => n3_pt a ha j hj q i)

theorem q4_sum (x y w u : Nat) (n : Nat) : gsum (fun i => ind (LibAccB3Nz.q4 x y w u i)) n ≤ 4 := by
  have pt : ∀ i, ind (LibAccB3Nz.q4 x y w u i)
      ≤ ind (Nat.beq x i) + ind (Nat.beq y i) + ind (Nat.beq w i) + ind (Nat.beq u i) := fun i => by
    unfold LibAccB3Nz.q4
    rw [LibAccW66Final.beq_sym x i, LibAccW66Final.beq_sym y i, LibAccW66Final.beq_sym w i, LibAccW66Final.beq_sym u i]
    cases Nat.beq i x <;> cases Nat.beq i y <;> cases Nat.beq i w <;> cases Nat.beq i u <;> decide
  refine Nat.le_trans (LibAccW66Cube.gs_le2 _ _ n (fun i _ => pt i)) ?_
  rw [LibAccW66Cube.gs_add, LibAccW66Cube.gs_add, LibAccW66Cube.gs_add]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (LibAccW66Final.beq_sum_le x n)
    (LibAccW66Final.beq_sum_le y n)) (LibAccW66Final.beq_sum_le w n)) (LibAccW66Final.beq_sum_le u n)

theorem pw2_add (d : Nat) : ∀ H, 2 ^ d * 2 ^ H = 2 ^ (d + H)
  | 0 => Nat.mul_one _
  | H + 1 => by
    show 2 ^ d * (2 ^ H * 2) = 2 ^ (d + H) * 2
    rw [← pw2_add d H]
    generalize 2 ^ d = p
    generalize 2 ^ H = r
    lib_nat

theorem svH (a : Nat → Nat) (j : Nat) (q : Nat → Bool) (n : Nat) :
    sv a j q n * 2 ^ (Hc a j q n) ≤ 2 ^ n * (2 + Hc a j q n) := by
  have s := surv_le a j q n
  have b := EE_bd a j q n
  have e12 : (EE a j q n).2.1 + (EE a j q n).2.2 ≤ 2 + Hc a j q n :=
    Nat.le_trans (Nat.add_le_add b.1 b.2.1) (Nat.le_of_eq (by generalize Hc a j q n = r; lib_nat))
  have s2 := Nat.mul_le_mul (Nat.le_trans s (Nat.mul_le_mul (Nat.le_refl _) e12)) (Nat.le_refl (2 ^ Hc a j q n))
  have eq : 2 ^ (EE a j q n).1 * (2 + Hc a j q n) * 2 ^ Hc a j q n = 2 ^ n * (2 + Hc a j q n) := by
    have hp : 2 ^ n = 2 ^ (EE a j q n).1 * 2 ^ Hc a j q n := by rw [pw2_add, b.2.2]
    rw [hp]
    generalize 2 ^ (EE a j q n).1 = p
    generalize 2 ^ Hc a j q n = r
    generalize Hc a j q n = h
    lib_nat
  rw [eq] at s2; exact s2

theorem pw_mono : ∀ (A B : Nat), A ≤ B → 2 ^ A ≤ 2 ^ B := by
  intro A B h
  obtain ⟨k, hk⟩ := Nat.le.dest h
  rw [← hk, ← pw2_add]
  exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (gs_pos k))

/-- **A four-zero survival count against N3.** -/
theorem svN3 (a : Nat → Nat) (ha : ∀ i, a i < 6) (j : Nat) (hj : j = 1 ∨ j = 2) (x y w u n : Nat) :
    sv a j (LibAccB3Nz.q4 x y w u) n * 2 ^ (N3 a n) ≤ 2 ^ n * (2 + N3 a n) * 16 := by
  let q := LibAccB3Nz.q4 x y w u
  have h1 : N3 a n ≤ Hc a j q n + 4 := Nat.le_trans (n3_le a ha j hj q n) (Nat.add_le_add_left (q4_sum x y w u n) _)
  have h2 : 2 ^ (N3 a n) ≤ 2 ^ (Hc a j q n) * 16 := by
    refine Nat.le_trans (pw_mono _ _ h1) (Nat.le_of_eq ?_)
    rw [← pw2_add]
  have h3 := svH a j q n
  have hc : Hc a j q n ≤ N3 a n := by
    unfold Hc N3
    refine LibAccW66Cube.gs_le2 _ _ n (fun i _ => ?_)
    show ind (xor (kap a j q i false) (kap a j q i true)) ≤ ind (nz3 (a i))
    cases hq : q i
    · rw [kap_out a j q i false hq, kap_out a j q i true hq]
      show ind (xor (beqF (pw 1) (pw (2 * j * a i))) (beqF (pw 2) (pw (2 * j * a i)))) ≤ _
      rw [half_tab j (a i) hj (ha i)]; exact Nat.le_refl _
    · rw [kap_in a j q i false hq, kap_in a j q i true hq]
      cases beqF (pw 0) (pw (2 * j * a i)) <;> exact Nat.zero_le _
  have s1 : sv a j q n * 2 ^ (N3 a n) ≤ sv a j q n * 2 ^ (Hc a j q n) * 16 := by
    have e : sv a j q n * 2 ^ (Hc a j q n) * 16 = sv a j q n * (2 ^ (Hc a j q n) * 16) := by
      generalize sv a j q n = s; generalize 2 ^ (Hc a j q n) = p; lib_nat
    rw [e]; exact Nat.mul_le_mul_left _ h2
  refine Nat.le_trans s1 (Nat.le_trans (Nat.mul_le_mul_right 16 h3) ?_)
  exact Nat.mul_le_mul_right 16 (Nat.mul_le_mul_left _ (Nat.add_le_add_left hc 2))

theorem forced (a : Nat → Nat) (ha : ∀ i, a i < 6) (j : Nat) (hj : j = 1 ∨ j = 2) (q : Nat → Bool) (p : Nat)
    (hq : q p = true) (hz : nz3 (a p) = false) (b : Bool) : kap a j q p b = true := by
  rw [kap_in a j q p b hq, forced_tab j (a p) hj (ha p), hz]; rfl

theorem odd3 (w : Nat) (hw : w < 6) (hz : nz3 w = false) (h0 : Nat.beq w 0 = false) : oddN w = true :=
  match w, hw, hz, h0 with
  | 0, _, _, h => absurd h (by decide)
  | 1, _, h, _ => absurd h (by decide)
  | 2, _, h, _ => absurd h (by decide)
  | 3, _, _, _ => rfl
  | 4, _, h, _ => absurd h (by decide)
  | 5, _, h, _ => absurd h (by decide)
  | k + 6, h, _, _ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 6 k))

theorem kill1 (a : Nat → Nat) (j : Nat) (q : Nat → Bool) (p n : Nat) (hp : p < n) (hq : q p = true)
    (h0 : Nat.beq (a p) 0 = true) : sv a j q n = 0 := by
  have e : a p = 0 := Nat.eq_of_beq_eq_true h0
  have k : ∀ b, kap a j q p b = true := fun b => by
    rw [kap_in a j q p b hq, e, Nat.mul_zero]; rfl
  exact sv_zero a j q n (dead_even a j q p n hp (k false) (k true) (by rw [e]; rfl))

theorem kill2 (a : Nat → Nat) (ha : ∀ i, a i < 6) (j : Nat) (hj : j = 1 ∨ j = 2) (q : Nat → Bool) (p r n : Nat)
    (hpr : p ≠ r) (hp : p < n) (hr : r < n) (hqp : q p = true) (hqr : q r = true)
    (hzp : nz3 (a p) = false) (hzr : nz3 (a r) = false) : sv a j q n = 0 := by
  match Nat.lt_or_ge p r with
  | .inl hl =>
    exact sv_zero a j q n (dead_two a j q p r n hl hr (forced a ha j hj q p hqp hzp false) (forced a ha j hj q p hqp hzp true)
      (forced a ha j hj q r hqr hzr false) (forced a ha j hj q r hqr hzr true))
  | .inr hg =>
    have hl : r < p := Nat.lt_of_le_of_ne hg (fun e => hpr e.symm)
    exact sv_zero a j q n (dead_two a j q r p n hl hp (forced a ha j hj q r hqr hzr false) (forced a ha j hj q r hqr hzr true)
      (forced a ha j hj q p hqp hzp false) (forced a ha j hj q p hqp hzp true))

/-- slot pattern: all four in the support, at least three not 0 mod 3. -/
def E4 (a : Nat → Nat) (x y w u : Nat) : Nat :=
  ind (nz3 (a x)) * ind (nz3 (a y)) * ind (nz3 (a w)) * ind (!Nat.beq (a u) 0)
  + ind (nz3 (a x)) * ind (nz3 (a y)) * ind (!Nat.beq (a w) 0) * ind (nz3 (a u))
  + ind (nz3 (a x)) * ind (!Nat.beq (a y) 0) * ind (nz3 (a w)) * ind (nz3 (a u))
  + ind (!Nat.beq (a x) 0) * ind (nz3 (a y)) * ind (nz3 (a w)) * ind (nz3 (a u))

theorem nz3_nz (w : Nat) (h : nz3 w = true) : Nat.beq w 0 = false := LibAccSurvGate.nz3_ne w h

theorem dead_E (a : Nat → Nat) (ha : ∀ i, a i < 6) (j : Nat) (hj : j = 1 ∨ j = 2) (x y w u n : Nat)
    (hx : x < n) (hy : y < n) (hw : w < n) (hu : u < n)
    (dxy : x ≠ y) (dxw : x ≠ w) (dxu : x ≠ u) (dyw : y ≠ w) (dyu : y ≠ u) (dwu : w ≠ u)
    (hE : E4 a x y w u = 0) : sv a j (LibAccB3Nz.q4 x y w u) n = 0 := by
  let q := LibAccB3Nz.q4 x y w u
  have qx : q x = true := by show LibAccB3Nz.q4 x y w u x = true; unfold LibAccB3Nz.q4; rw [LibMod.beq_self]; rfl
  have qy : q y = true := by show LibAccB3Nz.q4 x y w u y = true; unfold LibAccB3Nz.q4; rw [LibMod.beq_self]; cases Nat.beq y x <;> rfl
  have qw : q w = true := by
    show LibAccB3Nz.q4 x y w u w = true; unfold LibAccB3Nz.q4; rw [LibMod.beq_self]; cases Nat.beq w x <;> cases Nat.beq w y <;> rfl
  have qu : q u = true := by
    show LibAccB3Nz.q4 x y w u u = true; unfold LibAccB3Nz.q4; rw [LibMod.beq_self]
    cases Nat.beq u x <;> cases Nat.beq u y <;> cases Nat.beq u w <;> rfl
  cases sx : Nat.beq (a x) 0
  · cases sy : Nat.beq (a y) 0
    · cases sw : Nat.beq (a w) 0
      · cases su : Nat.beq (a u) 0
        · unfold E4 at hE
          rw [sx, sy, sw, su] at hE
          cases ix : nz3 (a x) <;> cases iy : nz3 (a y) <;> cases iw : nz3 (a w) <;> cases iu : nz3 (a u) <;>
            rw [ix, iy, iw, iu] at hE <;>
            first
              | exact absurd hE (by decide)
              | exact kill2 a ha j hj q x y n dxy hx hy qx qy ix iy
              | exact kill2 a ha j hj q x w n dxw hx hw qx qw ix iw
              | exact kill2 a ha j hj q x u n dxu hx hu qx qu ix iu
              | exact kill2 a ha j hj q y w n dyw hy hw qy qw iy iw
              | exact kill2 a ha j hj q y u n dyu hy hu qy qu iy iu
              | exact kill2 a ha j hj q w u n dwu hw hu qw qu iw iu
        · exact kill1 a j q u n hu qu su
      · exact kill1 a j q w n hw qw sw
    · exact kill1 a j q y n hy qy sy
  · exact kill1 a j q x n hx qx sx

/-- **Per quadruple.** -/
theorem quad_pt (a : Nat → Nat) (ha : ∀ i, a i < 6) (j : Nat) (hj : j = 1 ∨ j = 2) (x y w u n : Nat)
    (hx : x < n) (hy : y < n) (hw : w < n) (hu : u < n)
    (dxy : x ≠ y) (dxw : x ≠ w) (dxu : x ≠ u) (dyw : y ≠ w) (dyu : y ≠ u) (dwu : w ≠ u) :
    sv a j (LibAccB3Nz.q4 x y w u) n * 2 ^ (N3 a n) ≤ 2 ^ n * (2 + N3 a n) * 16 * E4 a x y w u := by
  cases hE : E4 a x y w u
  · rw [dead_E a ha j hj x y w u n hx hy hw hu dxy dxw dxu dyw dyu dwu hE, Nat.zero_mul]; exact Nat.zero_le _
  · refine Nat.le_trans (svN3 a ha j hj x y w u n) ?_
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le _)))

theorem poly75 : ∀ N, N * N * N * (N + 2) ≤ 75 * 2 ^ N
  | 0 => by decide
  | N + 1 => by
    have ih := poly75 N
    have hQ : N * N * N * (N + 2) ≤ N * N * N * N + 4 * (N * N * N) + 18 * (N * N) + 52 * N + 75 := by
      have : N * N * N * (N + 2) + (2 * (N * N * N) + 18 * (N * N) + 52 * N + 75)
          = N * N * N * N + 4 * (N * N * N) + 18 * (N * N) + 52 * N + 75 := by lib_nat
      rw [← this]; exact Nat.le_add_right _ _
    have key : ∀ M, M * M * M * M + 4 * (M * M * M) + 18 * (M * M) + 52 * M + 75 ≤ 75 * 2 ^ M := by
      intro M
      induction M with
      | zero => decide
      | succ M ihM =>
        have e : (M + 1) * (M + 1) * (M + 1) * (M + 1) + 4 * ((M + 1) * (M + 1) * (M + 1)) + 18 * ((M + 1) * (M + 1))
            + 52 * (M + 1) + 75 + (M * M * M * M + 0 * (M * M * M) + 0 * (M * M) + 0 * M + 0)
            = 2 * (M * M * M * M + 4 * (M * M * M) + 18 * (M * M) + 52 * M + 75) := by lib_nat
        have h2 : (M + 1) * (M + 1) * (M + 1) * (M + 1) + 4 * ((M + 1) * (M + 1) * (M + 1)) + 18 * ((M + 1) * (M + 1))
            + 52 * (M + 1) + 75 ≤ 2 * (M * M * M * M + 4 * (M * M * M) + 18 * (M * M) + 52 * M + 75) := by
          rw [← e]; exact Nat.le_add_right _ _
        refine Nat.le_trans h2 ?_
        show _ ≤ 75 * (2 ^ M * 2)
        have e2 : 75 * (2 ^ M * 2) = 2 * (75 * 2 ^ M) := by generalize 2 ^ M = p; lib_nat
        rw [e2]; exact Nat.mul_le_mul_left 2 ihM
    have hQ1 : (N + 1) * (N + 1) * (N + 1) * (N + 1 + 2)
        ≤ (N + 1) * (N + 1) * (N + 1) * (N + 1) + 4 * ((N + 1) * (N + 1) * (N + 1)) + 18 * ((N + 1) * (N + 1))
          + 52 * (N + 1) + 75 := by
      have : (N + 1) * (N + 1) * (N + 1) * (N + 1 + 2) + (2 * ((N + 1) * (N + 1) * (N + 1)) + 18 * ((N + 1) * (N + 1))
          + 52 * (N + 1) + 75) = (N + 1) * (N + 1) * (N + 1) * (N + 1) + 4 * ((N + 1) * (N + 1) * (N + 1))
          + 18 * ((N + 1) * (N + 1)) + 52 * (N + 1) + 75 := by lib_nat
      rw [← this]; exact Nat.le_add_right _ _
    exact Nat.le_trans hQ1 (key (N + 1))

theorem prod4 (f g h k : Nat → Nat) (n : Nat) :
    gsum (fun x => gsum (fun y => gsum (fun w => gsum (fun u => f x * g y * h w * k u) n) n) n) n
      = gsum f n * gsum g n * gsum h n * gsum k n := by
  have L1 : ∀ x y w, gsum (fun u => f x * g y * h w * k u) n = f x * g y * h w * gsum k n := fun x y w =>
    LibAccW66Cube.gs_mulL k (f x * g y * h w) n
  have L2 : ∀ x y, gsum (fun w => gsum (fun u => f x * g y * h w * k u) n) n = f x * g y * gsum h n * gsum k n := fun x y => by
    rw [LibAccW66Cube.gs_eq _ (fun w => f x * g y * h w * gsum k n) n (fun w _ => L1 x y w),
      LibAccW66Cube.gs_mulR (fun w => f x * g y * h w) (gsum k n) n, LibAccW66Cube.gs_mulL h (f x * g y) n]
  have L3 : ∀ x, gsum (fun y => gsum (fun w => gsum (fun u => f x * g y * h w * k u) n) n) n
      = f x * gsum g n * gsum h n * gsum k n := fun x => by
    rw [LibAccW66Cube.gs_eq _ (fun y => f x * g y * gsum h n * gsum k n) n (fun y _ => L2 x y),
      LibAccW66Cube.gs_mulR (fun y => f x * g y * gsum h n) (gsum k n) n,
      LibAccW66Cube.gs_mulR (fun y => f x * g y) (gsum h n) n, LibAccW66Cube.gs_mulL g (f x) n]
  rw [LibAccW66Cube.gs_eq _ (fun x => f x * gsum g n * gsum h n * gsum k n) n (fun x _ => L3 x),
    LibAccW66Cube.gs_mulR (fun x => f x * gsum g n * gsum h n) (gsum k n) n,
    LibAccW66Cube.gs_mulR (fun x => f x * gsum g n) (gsum h n) n,
    LibAccW66Cube.gs_mulR f (gsum g n) n]

theorem ind_nz3_le (w : Nat) : ind (nz3 w) ≤ ind (!Nat.beq w 0) := by
  cases h : nz3 w
  · exact Nat.zero_le _
  · rw [LibAccSurvGate.nz3_ne w h]; exact Nat.le_refl _

def G4 (n : Nat) (F : Nat → Nat → Nat → Nat → Nat) : Nat :=
  gsum (fun x => gsum (fun y => gsum (fun w => gsum (fun u => F x y w u) n) n) n) n

theorem G4_add (n : Nat) (F G : Nat → Nat → Nat → Nat → Nat) :
    G4 n (fun x y w u => F x y w u + G x y w u) = G4 n F + G4 n G := by
  unfold G4
  rw [← LibAccW66Cube.gs_add]
  refine LibAccW66Cube.gs_eq _ _ n (fun x _ => ?_)
  rw [← LibAccW66Cube.gs_add]
  refine LibAccW66Cube.gs_eq _ _ n (fun y _ => ?_)
  rw [← LibAccW66Cube.gs_add]
  refine LibAccW66Cube.gs_eq _ _ n (fun w _ => ?_)
  exact LibAccW66Cube.gs_add _ _ n

/-- Sum of the slot pattern over all ordered quadruples: exactly 4 N3^3 S. -/
theorem E4_sum (a : Nat → Nat) (n : Nat) :
    G4 n (E4 a) = 4 * (N3 a n * N3 a n * N3 a n * LibAccW65Sum.S a n) := by
  let i3 : Nat → Nat := fun i => ind (nz3 (a i))
  let s0 : Nat → Nat := fun i => ind (!Nat.beq (a i) 0)
  have h1 : G4 n (E4 a) = G4 n (fun x y w u => i3 x * i3 y * i3 w * s0 u) + G4 n (fun x y w u => i3 x * i3 y * s0 w * i3 u)
      + G4 n (fun x y w u => i3 x * s0 y * i3 w * i3 u) + G4 n (fun x y w u => s0 x * i3 y * i3 w * i3 u) := by
    rw [← G4_add, ← G4_add, ← G4_add]; rfl
  rw [h1]
  unfold G4
  rw [prod4, prod4, prod4, prod4]
  show gsum i3 n * gsum i3 n * gsum i3 n * gsum s0 n + gsum i3 n * gsum i3 n * gsum s0 n * gsum i3 n
    + gsum i3 n * gsum s0 n * gsum i3 n * gsum i3 n + gsum s0 n * gsum i3 n * gsum i3 n * gsum i3 n
    = 4 * (gsum i3 n * gsum i3 n * gsum i3 n * gsum s0 n)
  generalize gsum i3 n = A
  generalize gsum s0 n = B
  lib_nat

def dst (x y w u : Nat) : Bool :=
  !Nat.beq x y && !Nat.beq x w && !Nat.beq x u && !Nat.beq y w && !Nat.beq y u && !Nat.beq w u

theorem ne_of_bf (x y : Nat) (h : Nat.beq x y = false) : x ≠ y := fun e => by
  rw [e, LibMod.beq_self] at h; exact Bool.noConfusion h

theorem dst_ne (x y w u : Nat) (h : dst x y w u = true) :
    x ≠ y ∧ x ≠ w ∧ x ≠ u ∧ y ≠ w ∧ y ≠ u ∧ w ≠ u := by
  unfold dst at h
  cases h1 : Nat.beq x y <;> cases h2 : Nat.beq x w <;> cases h3 : Nat.beq x u <;> cases h4 : Nat.beq y w <;>
    cases h5 : Nat.beq y u <;> cases h6 : Nat.beq w u <;> rw [h1, h2, h3, h4, h5, h6] at h <;>
    first
      | exact Bool.noConfusion h
      | exact ⟨ne_of_bf _ _ h1, ne_of_bf _ _ h2, ne_of_bf _ _ h3, ne_of_bf _ _ h4, ne_of_bf _ _ h5, ne_of_bf _ _ h6⟩

/-- Surviving (quadruple, beta) pairs of one gate for one Fourier index. -/
def SV4 (a : Nat → Nat) (j n : Nat) : Nat :=
  G4 n (fun x y w u => ind (dst x y w u) * LibAccSurvQ.sv a j (LibAccB3Nz.q4 x y w u) n)

theorem pt4 (a : Nat → Nat) (ha : ∀ i, a i < 6) (j : Nat) (hj : j = 1 ∨ j = 2) (n x y w u : Nat)
    (hx : x < n) (hy : y < n) (hw : w < n) (hu : u < n) :
    ind (dst x y w u) * LibAccSurvQ.sv a j (LibAccB3Nz.q4 x y w u) n * 2 ^ (N3 a n)
      ≤ 2 ^ n * (2 + N3 a n) * 16 * E4 a x y w u := by
  cases hd : dst x y w u
  · show 0 * _ * _ ≤ _
    rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.zero_le _
  · obtain ⟨d1, d2, d3, d4, d5, d6⟩ := dst_ne x y w u hd
    show 1 * _ * _ ≤ _
    rw [Nat.one_mul]
    exact quad_pt a ha j hj x y w u n hx hy hw hu d1 d2 d3 d4 d5 d6

theorem G4_le (n : Nat) (F G : Nat → Nat → Nat → Nat → Nat)
    (h : ∀ x y w u, x < n → y < n → w < n → u < n → F x y w u ≤ G x y w u) : G4 n F ≤ G4 n G := by
  unfold G4
  refine LibAccW66Cube.gs_le2 _ _ n (fun x hx => ?_)
  refine LibAccW66Cube.gs_le2 _ _ n (fun y hy => ?_)
  refine LibAccW66Cube.gs_le2 _ _ n (fun w hw => ?_)
  exact LibAccW66Cube.gs_le2 _ _ n (fun u hu => h x y w u hx hy hw hu)

theorem G4_mulR (n c : Nat) (F : Nat → Nat → Nat → Nat → Nat) :
    G4 n (fun x y w u => F x y w u * c) = G4 n F * c := by
  unfold G4
  rw [← LibAccW66Cube.gs_mulR]
  refine LibAccW66Cube.gs_eq _ _ n (fun x _ => ?_)
  rw [← LibAccW66Cube.gs_mulR]
  refine LibAccW66Cube.gs_eq _ _ n (fun y _ => ?_)
  rw [← LibAccW66Cube.gs_mulR]
  refine LibAccW66Cube.gs_eq _ _ n (fun w _ => ?_)
  exact LibAccW66Cube.gs_mulR _ c n

theorem G4_mulL (n c : Nat) (F : Nat → Nat → Nat → Nat → Nat) :
    G4 n (fun x y w u => c * F x y w u) = c * G4 n F := by
  rw [Nat.mul_comm c (G4 n F), ← G4_mulR n c F]
  unfold G4
  refine LibAccW66Cube.gs_eq _ _ n (fun x _ => LibAccW66Cube.gs_eq _ _ n (fun y _ =>
    LibAccW66Cube.gs_eq _ _ n (fun w _ => LibAccW66Cube.gs_eq _ _ n (fun u _ => Nat.mul_comm _ _))))

/-- **Q2: one gate, one Fourier index j in {1, 2}: surviving (ordered distinct quadruple, beta) pairs
    are at most 16 * 4 * 75 * S * 2^n = 4800 S 2^n.** -/
theorem gate4 (a : Nat → Nat) (ha : ∀ i, a i < 6) (j : Nat) (hj : j = 1 ∨ j = 2) (n : Nat) :
    SV4 a j n ≤ 16 * 4 * 75 * LibAccW65Sum.S a n * 2 ^ n := by
  have s1 : SV4 a j n * 2 ^ (N3 a n) ≤ G4 n (fun x y w u => 2 ^ n * (2 + N3 a n) * 16 * E4 a x y w u) := by
    unfold SV4
    rw [← G4_mulR]
    exact G4_le n _ _ (fun x y w u hx hy hw hu => pt4 a ha j hj n x y w u hx hy hw hu)
  rw [G4_mulL, E4_sum] at s1
  have s2 : 2 ^ n * (2 + N3 a n) * 16 * (4 * (N3 a n * N3 a n * N3 a n * LibAccW65Sum.S a n))
      = 2 ^ n * 16 * 4 * LibAccW65Sum.S a n * (N3 a n * N3 a n * N3 a n * (N3 a n + 2)) := by
    generalize 2 ^ n = P; generalize N3 a n = N; generalize LibAccW65Sum.S a n = s
    generalize (16 : Nat) = A; generalize (4 : Nat) = B; lib_nat
  rw [s2] at s1
  have s3 := Nat.le_trans s1 (Nat.mul_le_mul_left (2 ^ n * 16 * 4 * LibAccW65Sum.S a n) (poly75 (N3 a n)))
  have e3 : 2 ^ n * 16 * 4 * LibAccW65Sum.S a n * (75 * 2 ^ N3 a n) = 16 * 4 * 75 * LibAccW65Sum.S a n * 2 ^ n * 2 ^ N3 a n := by
    generalize 2 ^ n = P; generalize 2 ^ N3 a n = Q; generalize LibAccW65Sum.S a n = s
    generalize (16 : Nat) = A; generalize (4 : Nat) = B; generalize (75 : Nat) = C; lib_nat
  rw [e3] at s3
  have s4 : 2 ^ (N3 a n) * SV4 a j n ≤ 2 ^ (N3 a n) * (16 * 4 * 75 * LibAccW65Sum.S a n * 2 ^ n) := by
    rw [Nat.mul_comm (2 ^ (N3 a n)), Nat.mul_comm (2 ^ (N3 a n))]; exact s3
  exact Nat.le_of_mul_le_mul_left s4 (gs_pos _)

/-- j = 0: no distinct quadruple survives. -/
theorem gate4_j0 (a : Nat → Nat) (n : Nat) : SV4 a 0 n = 0 := by
  have z : G4 n (fun x y w u => ind (dst x y w u) * LibAccSurvQ.sv a 0 (LibAccB3Nz.q4 x y w u) n) ≤ G4 n (fun _ _ _ _ => 0) := by
    refine G4_le n _ _ (fun x y w u hx hy _ _ => ?_)
    cases hd : dst x y w u
    · show 0 * _ ≤ 0; rw [Nat.zero_mul]; exact Nat.le_refl 0
    · obtain ⟨d1, _, _, _, _, _⟩ := dst_ne x y w u hd
      have qx : LibAccB3Nz.q4 x y w u x = true := by unfold LibAccB3Nz.q4; rw [LibMod.beq_self]; rfl
      have qy : LibAccB3Nz.q4 x y w u y = true := by
        unfold LibAccB3Nz.q4; rw [LibMod.beq_self]; cases Nat.beq y x <;> rfl
      have k : ∀ (p : Nat) (b : Bool), LibAccB3Nz.q4 x y w u p = true → kap a 0 (LibAccB3Nz.q4 x y w u) p b = true :=
        fun p b hp => by rw [kap_in a 0 _ p b hp, Nat.mul_zero, Nat.zero_mul]; rfl
      have sz : LibAccSurvQ.sv a 0 (LibAccB3Nz.q4 x y w u) n = 0 := by
        match Nat.lt_or_ge x y with
        | .inl hl => exact sv_zero a 0 _ n (dead_two a 0 _ x y n hl hy (k x false qx) (k x true qx) (k y false qy) (k y true qy))
        | .inr hg =>
          have hl : y < x := Nat.lt_of_le_of_ne hg (fun e => d1 e.symm)
          exact sv_zero a 0 _ n (dead_two a 0 _ y x n hl hx (k y false qy) (k y true qy) (k x false qx) (k x true qx))
      rw [sz, Nat.mul_zero]; exact Nat.le_refl 0
  have g0 : G4 n (fun _ _ _ _ => 0) = 0 := by
    have := G4_mulR n 0 (fun _ _ _ _ => 0)
    rw [Nat.mul_zero] at this
    exact this
  exact Nat.eq_zero_of_le_zero (Nat.le_trans z (Nat.le_of_eq g0))

end LibAccB3Gate

#print axioms LibAccB3Gate.kap_in
#print axioms LibAccB3Gate.kap_out
#print axioms LibAccB3Gate.n3_pt
#print axioms LibAccB3Gate.n3_le
#print axioms LibAccB3Gate.q4_sum
#print axioms LibAccB3Gate.pw2_add
#print axioms LibAccB3Gate.svH
#print axioms LibAccB3Gate.pw_mono
#print axioms LibAccB3Gate.svN3
#print axioms LibAccB3Gate.forced
#print axioms LibAccB3Gate.odd3
#print axioms LibAccB3Gate.kill1
#print axioms LibAccB3Gate.kill2
#print axioms LibAccB3Gate.E4
#print axioms LibAccB3Gate.nz3_nz
#print axioms LibAccB3Gate.dead_E
#print axioms LibAccB3Gate.quad_pt
#print axioms LibAccB3Gate.poly75
#print axioms LibAccB3Gate.prod4
#print axioms LibAccB3Gate.ind_nz3_le
#print axioms LibAccB3Gate.G4
#print axioms LibAccB3Gate.G4_add
#print axioms LibAccB3Gate.E4_sum
#print axioms LibAccB3Gate.dst
#print axioms LibAccB3Gate.ne_of_bf
#print axioms LibAccB3Gate.dst_ne
#print axioms LibAccB3Gate.SV4
#print axioms LibAccB3Gate.pt4
#print axioms LibAccB3Gate.G4_le
#print axioms LibAccB3Gate.G4_mulR
#print axioms LibAccB3Gate.G4_mulL
#print axioms LibAccB3Gate.gate4
#print axioms LibAccB3Gate.gate4_j0
