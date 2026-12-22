import lib.acc.AccDep2Sub
/-
  lib/acc/AccDep2Hard.lean — T46 shared library, P vs NP cell 5' (round 377, wall W60: general targets).
  The depth-2 separation bound for an arbitrary target g, through the interface Hard6 g k s: no output determined by
  s forms mod 6 on the k-cube equals g. MOD_5 satisfies it when 4 L ≤ k and 6^L 6^s < 7^L (hard_mod5, from
  AccSignDag.lin_gen). dep2_sep_g / dep2_sub_g: AccDep2Sep.dep2_sep and AccDep2Sub.dep2_sub with Hard6 of the target
  (restricted to the input set X, others 0) in place of MOD_5 — the interface through which an NP target enters.
    hard_mod5, dep2_sep_g, emb_mod5, dep2_sub_g
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccDep2Hard
open LibMod
open LibAccMod2Affine (sw beq_ne)
open LibAccDep2Sep (gsum gsum_congr cntS selF cnt_lt gval Sep Fm dep2_inv)
open LibAccDep2Sub (emb sw_emb sel_mem lnz lnz_lt lnz_spec)

/-- g on the k-cube is not determined by s forms mod 6. -/
def Hard6 (g : (Nat → Bool) → Bool) (k s : Nat) : Prop :=
  ∀ (A : Nat → Nat → Nat) (Out : (Nat → Bool) → Bool),
    (∀ x y, (∀ i, i < s → md 6 (sw (A i) x k) = md 6 (sw (A i) y k)) → Out x = Out y) → (∀ y, Out y = g y) → False

theorem hard_mod5 (k s L : Nat) (hL : 6 ^ L * 6 ^ s < 7 ^ L) (hn : L * 4 ≤ k) :
    Hard6 (fun y => Nat.beq (md 5 (sw (fun _ => 1) y k)) 0) k s :=
  fun A Out hinv hc => LibAccSignDag.lin_gen s A L k hL hn Out hc hinv

/-- **Depth-2 separation, general target.** -/
theorem dep2_sep_g (S : Nat → Bool) (k : Nat) (a h : Nat → Nat → Nat) (J : Nat → Nat) (r : Nat) (T : Nat → Bool)
    (g : (Nat → Bool) → Bool) (hsep : Sep S k a J r) (hard : Hard6 g k (cntS S r + 1))
    (hc : ∀ x, T (md 6 (gsum (gval k a h x) r)) = g x) : False :=
  hard (Fm S a h J r) (fun x => T (md 6 (gsum (gval k a h x) r)))
    (fun x y hf => by
      show T (md 6 (gsum (gval k a h x) r)) = T (md 6 (gsum (gval k a h y) r))
      rw [dep2_inv S k a h J r hsep x y hf]) hc

theorem emb_mod5 (P : Nat → Bool) (n : Nat) (y : Nat → Bool) :
    Nat.beq (md 5 (sw (fun _ => 1) (emb P y) n)) 0 = Nat.beq (md 5 (sw (fun _ => 1) y (cntS P n))) 0 := by
  rw [sw_emb P (fun _ => 1) y n]

/-- **Depth-2 separation on a subcube, general target f on n bits** (restricted to X = {P}, others 0). -/
theorem dep2_sub_g (P : Nat → Bool) (S : Nat → Bool) (n : Nat) (a h : Nat → Nat → Nat) (r : Nat) (T : Nat → Bool)
    (f : (Nat → Bool) → Bool)
    (hsep : ∀ i, i < r → S i = false → ∀ j j', j < n → j' < n → P j = true → P j' = true →
      Nat.beq (md 6 (a i j)) 0 = false → Nat.beq (md 6 (a i j')) 0 = false → j = j')
    (kpos : 0 < cntS P n) (hard : Hard6 (fun y => f (emb P y)) (cntS P n) (cntS S r + 1))
    (hc : ∀ x, T (md 6 (gsum (gval n a h x) r)) = f x) : False := by
  have npos : 0 < n := by
    cases n with
    | zero => exact absurd kpos (Nat.lt_irrefl 0)
    | succ m => exact Nat.succ_pos m
  let a' : Nat → Nat → Nat := fun i t => a i (selF P n t)
  let J' : Nat → Nat := fun i => cond (P (lnz P (a i) n)) (cntS P (lnz P (a i) n)) 0
  apply dep2_sep_g S (cntS P n) a' h J' r T (fun y => f (emb P y)) _ hard
  · intro y
    have e := hc (emb P y)
    have g : gsum (gval n a h (emb P y)) r = gsum (gval (cntS P n) a' h y) r := by
      apply gsum_congr
      intro i _
      show h i (md 6 (sw (a i) (emb P y) n)) = h i (md 6 (sw (a' i) y (cntS P n)))
      rw [sw_emb P (a i) y n]
    rw [g] at e
    exact e
  · intro i hi hS
    have spec := lnz_spec P (a i) n (hsep i hi hS)
    cases hq : P (lnz P (a i) n)
    · refine ⟨?_, ?_⟩
      · show cond (P (lnz P (a i) n)) _ 0 < _
        rw [hq]; exact kpos
      · intro t ht _
        match sel_mem P n t ht with
        | ⟨m1, m2, _⟩ =>
          exact spec _ m1 m2 (fun e => by rw [← e, m2] at hq; exact absurd hq (fun w => Bool.noConfusion w))
    · refine ⟨?_, ?_⟩
      · show cond (P (lnz P (a i) n)) (cntS P (lnz P (a i) n)) 0 < _
        rw [hq]; exact cnt_lt P _ n hq (lnz_lt P (a i) n npos)
      · intro t ht hne
        match sel_mem P n t ht with
        | ⟨m1, m2, m3⟩ =>
          exact spec _ m1 m2 (fun e => hne (by
            show t = cond (P (lnz P (a i) n)) (cntS P (lnz P (a i) n)) 0
            rw [hq, ← e, m3]; rfl))

end LibAccDep2Hard

#print axioms LibAccDep2Hard.hard_mod5
#print axioms LibAccDep2Hard.dep2_sep_g
#print axioms LibAccDep2Hard.emb_mod5
#print axioms LibAccDep2Hard.dep2_sub_g
