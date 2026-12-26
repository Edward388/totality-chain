/-
  lib/acc/AccM6Joint.lean — T46 shared library, P vs NP cell 5' (round 944b, joint kill rule of round 939, both halves).
  **Joint kill for functions that read the mod-3 residues of r gates and the input otherwise only through
  flip-invariant data.** KillG unrolls the condition gate by gate (for every character c < 3 of the last gate's
  mod-3 residue and every value v < 3 it was fixed to, the shifted J kills the rest), ending in a nonempty set T of
  kill positions under whose flip the remaining function is invariant. jointG: then LfV of the function is 0. With
  the mod-2 parts of MOD_6 gates as the flip-invariant data (crt_md, mk_sv, par_keep: flipping a set T of even
  weight in every gate keeps all parities) this gives gates6_zero, the full round-939 rule: if for every choice of
  characters a nonempty set of kill positions has even weight in every gate (KillP), the functional kills every
  function of the r residues mod 6. Lean 4 core only,
  proofs by hand, no axioms.
-/
import lib.acc.AccFlipZero
namespace LibAccM6Joint
set_option autoImplicit false
open LibAccF4
open LibAccM3Joint (LfV LfV_congr LfV_congrJ LfV_add svL split3 piece Lf_V)
open LibAccFlipZero (flipT Congr flip_zero)
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccM3Lf (Lf)

/-- The unrolled joint kill condition. -/
def KillG (a : Nat → Nat → Nat) (n : Nat) : Nat → (Nat → Nat) → (List Nat → (Nat → Bool) → Bool) → Prop
  | 0, J, Φ => ∃ T : Nat → Bool, (∀ i, T i = true → i < n) ∧ (∃ i, T i = true) ∧ (∀ i, T i = true → pw (J i) = .o) ∧
      Congr (fun y => bf (Φ [] y)) ∧ (∀ y, Φ [] (flipT T y) = Φ [] y)
  | r + 1, J, Φ => ∀ c, c < 3 → ∀ v, v < 3 → KillG a n r (fun i => J i + 2 * c * a r i) (fun L y => Φ (v :: L) y)

/-- **Joint kill (general form).** -/
theorem jointG (a : Nat → Nat → Nat) (n : Nat) : ∀ (r : Nat) (J : Nat → Nat) (Φ : List Nat → (Nat → Bool) → Bool),
    KillG a n r J Φ → LfV J n (fun y => bf (Φ (svL a y n r) y)) = .z
  | 0, J, Φ, ⟨T, hT, hne, hK, hc, hinv⟩ =>
    flip_zero J n T (fun y => bf (Φ [] y)) hc hT hne hK (fun y => by
      show bf (Φ [] (flipT T y)) = bf (Φ [] y)
      rw [hinv y])
  | r + 1, J, Φ, hK => by
    have e : ∀ y, bf (Φ (svL a y n (r + 1)) y)
        = add (add (mul (bf (Nat.beq (md 3 (sw (a r) y n)) 0)) (bf (Φ (0 :: svL a y n r) y)))
            (mul (bf (Nat.beq (md 3 (sw (a r) y n)) 1)) (bf (Φ (1 :: svL a y n r) y))))
          (mul (bf (Nat.beq (md 3 (sw (a r) y n)) 2)) (bf (Φ (2 :: svL a y n r) y))) := fun y =>
      split3 (fun L => Φ L y) (svL a y n r) _ (LibMod.md_lt (by decide) _)
    rw [LfV_congr J n _ _ e, LfV_add, LfV_add]
    have pc : ∀ v, v < 3 → LfV J n (fun y => mul (bf (Nat.beq (md 3 (sw (a r) y n)) v)) (bf (Φ (v :: svL a y n r) y))) = .z :=
      fun v hv => piece J a n r v hv (fun y => bf (Φ (v :: svL a y n r) y))
        (by
          rw [LfV_congrJ J (fun i => J i + 2 * 0 * a r i) (fun i => by
            show pw (J i) = pw (J i + 2 * 0 * a r i)
            rw [Nat.mul_zero, Nat.zero_mul]; rfl)]
          exact jointG a n r _ (fun L y => Φ (v :: L) y) (hK 0 (by decide) v hv))
        (jointG a n r _ (fun L y => Φ (v :: L) y) (hK 1 (by decide) v hv))
        (jointG a n r _ (fun L y => Φ (v :: L) y) (hK 2 (by decide) v hv))
    rw [pc 0 (by decide), pc 1 (by decide), pc 2 (by decide)]
    rfl

theorem jointGB (a : Nat → Nat → Nat) (n r : Nat) (J : Nat → Nat) (Φ : List Nat → (Nat → Bool) → Bool)
    (hK : KillG a n r J Φ) : Lf J n (fun y => Φ (svL a y n r) y) = .z := by
  rw [Lf_V]; exact jointG a n r J Φ hK

/-- the residue mod 6 with given residues mod 3 and mod 2. -/
def crt (v p : Nat) : Nat :=
  cond (Nat.beq p 0) (cond (Nat.beq v 0) 0 (cond (Nat.beq v 1) 4 2)) (cond (Nat.beq v 0) 3 (cond (Nat.beq v 1) 1 5))

theorem crt_small : ∀ s, s < 6 → crt (md 3 s) (md 2 s) = s
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | s + 6, h => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 6 s))

theorem crt_md (t : Nat) : crt (md 3 t) (md 2 t) = md 6 t := by
  have e := LibMod.spec 6 t
  have hs := LibMod.md_lt (by decide : 0 < 6) t
  generalize LibMod.dv 6 t = q at e
  generalize md 6 t = s at e hs ⊢
  subst e
  have a3 : md 3 (6 * q + s) = md 3 s := by
    rw [show 6 * q + s = s + 3 * (2 * q) by lib_nat]
    exact LibMod.md_add_mul (by decide) s (2 * q)
  have a2 : md 2 (6 * q + s) = md 2 s := by
    rw [show 6 * q + s = s + 2 * (3 * q) by lib_nat]
    exact LibMod.md_add_mul (by decide) s (3 * q)
  rw [a3, a2]
  exact crt_small s hs

/-- residues mod 6 of the first r gates, gate r - 1 first. -/
def sv6 (a : Nat → Nat → Nat) (y : Nat → Bool) (n : Nat) : Nat → List Nat
  | 0 => []
  | r + 1 => md 6 (sw (a r) y n) :: sv6 a y n r

/-- rebuild residues mod 6 from residues mod 3 (list) and the gates' parities (read from y). -/
def mk (a : Nat → Nat → Nat) (n : Nat) (y : Nat → Bool) : Nat → List Nat → List Nat
  | 0, _ => []
  | _ + 1, [] => []
  | r + 1, v :: L => crt v (md 2 (sw (a r) y n)) :: mk a n y r L

theorem mk_sv (a : Nat → Nat → Nat) (n : Nat) (y : Nat → Bool) : ∀ r, mk a n y r (svL a y n r) = sv6 a y n r
  | 0 => rfl
  | r + 1 => by
    show crt (md 3 (sw (a r) y n)) (md 2 (sw (a r) y n)) :: mk a n y r (svL a y n r) = md 6 (sw (a r) y n) :: sv6 a y n r
    rw [crt_md, mk_sv a n y r]

theorem sw_flip (a : Nat → Nat) (y T : Nat → Bool) : ∀ n, md 2 (sw a (flipT T y) n) = md 2 (sw a y n + sw a T n)
  | 0 => rfl
  | n + 1 => by
    show md 2 (sw a (flipT T y) n + cond (xor (y n) (T n)) (a n) 0)
      = md 2 (sw a y n + cond (y n) (a n) 0 + (sw a T n + cond (T n) (a n) 0))
    rw [LibMod.md_add (by decide : 0 < 2) (sw a (flipT T y) n), sw_flip a y T n, ← LibMod.md_add (by decide : 0 < 2)]
    cases y n <;> cases T n
    · rfl
    · show md 2 (sw a y n + sw a T n + a n) = md 2 (sw a y n + 0 + (sw a T n + a n))
      congr 1; lib_nat
    · show md 2 (sw a y n + sw a T n + a n) = md 2 (sw a y n + a n + (sw a T n + 0))
      congr 1; lib_nat
    · show md 2 (sw a y n + sw a T n + 0) = md 2 (sw a y n + a n + (sw a T n + a n))
      have : sw a y n + a n + (sw a T n + a n) = sw a y n + sw a T n + 0 + 2 * a n := by lib_nat
      rw [this, LibMod.md_add_mul (by decide)]

theorem par_keep (a : Nat → Nat) (y T : Nat → Bool) (n : Nat) (hT : md 2 (sw a T n) = 0) :
    md 2 (sw a (flipT T y) n) = md 2 (sw a y n) := by
  rw [sw_flip, LibMod.md_add (by decide : 0 < 2), hT, Nat.add_zero, LibMod.md_md (by decide)]

/-- the unrolled condition for MOD_6 gates: characters of the mod-3 parts, then a nonempty set of kill positions
  of even weight in each of the R gates. -/
def KillP (a : Nat → Nat → Nat) (n R : Nat) : Nat → (Nat → Nat) → Prop
  | 0, J => ∃ T : Nat → Bool, (∀ i, T i = true → i < n) ∧ (∃ i, T i = true) ∧ (∀ i, T i = true → pw (J i) = .o) ∧
      (∀ g, g < R → md 2 (sw (a g) T n) = 0)
  | r + 1, J => ∀ c, c < 3 → KillP a n R r (fun i => J i + 2 * c * a r i)

theorem kp_kg (a : Nat → Nat → Nat) (n R : Nat) : ∀ (r : Nat) (J : Nat → Nat) (H : List Nat → (Nat → Bool) → Bool),
    r ≤ R → KillP a n R r J → (∀ L, Congr (fun y => bf (H L y))) →
    (∀ L y T, (∀ g, g < R → md 2 (sw (a g) T n) = 0) → H L (flipT T y) = H L y) →
    KillG a n r J (fun L y => H (mk a n y r L) y)
  | 0, J, H, _, ⟨T, hT, hne, hK, hev⟩, hc, hinv => ⟨T, hT, hne, hK, hc [], fun y => hinv [] y T hev⟩
  | r + 1, J, H, hr, hK, hc, hinv => fun c hc3 v _ =>
    kp_kg a n R r _ (fun L y => H (crt v (md 2 (sw (a r) y n)) :: L) y) (Nat.le_of_succ_le hr) (hK c hc3)
      (fun L y y' h => by
        show bf (H (crt v (md 2 (sw (a r) y n)) :: L) y) = bf (H (crt v (md 2 (sw (a r) y' n)) :: L) y')
        rw [LibAccMod2Affine.sw_congr (a r) y y' n (fun k _ => h k)]
        exact hc _ y y' h)
      (fun L y T hev => by
        show H (crt v (md 2 (sw (a r) (flipT T y) n)) :: L) (flipT T y) = H (crt v (md 2 (sw (a r) y n)) :: L) y
        rw [par_keep (a r) y T n (hev r (Nat.lt_of_succ_le hr))]
        exact hinv _ y T hev)

/-- **Joint kill for r MOD_6 gates (round 939 rule).** If KillP holds, the product functional kills every function
  of the residues mod 6 of the r gates. -/
theorem gates6_zero (a : Nat → Nat → Nat) (n r : Nat) (J : Nat → Nat) (hK : KillP a n r r J) (F : List Nat → Bool) :
    Lf J n (fun y => F (sv6 a y n r)) = .z := by
  have h := jointGB a n r J (fun L y => F (mk a n y r L))
    (kp_kg a n r r J (fun L _ => F L) (Nat.le_refl r) hK (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl))
  rw [LibAccM3Lf.Lf_congr J n _ _ (fun y => (congrArg F (mk_sv a n y r)).symm)]
  exact h

end LibAccM6Joint

#print axioms LibAccM6Joint.jointG
#print axioms LibAccM6Joint.jointGB
#print axioms LibAccM6Joint.crt_small
#print axioms LibAccM6Joint.crt_md
#print axioms LibAccM6Joint.mk_sv
#print axioms LibAccM6Joint.sw_flip
#print axioms LibAccM6Joint.par_keep
#print axioms LibAccM6Joint.kp_kg
#print axioms LibAccM6Joint.gates6_zero
