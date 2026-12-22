import lib.acc.AccKillJunta
/-
  lib/acc/AccSignBlk.lean — T46 shared library, P vs NP cell 5' (round 345, wall W58: signed blocks). Restrictions
  with literals of both signs. A polarity pattern p and the block embedding e = embB D β u give the input
  x_j = p_j xor e_j: on a chosen bit of block g it is u_g (p_j = false) or ¬u_g (p_j = true), off the chosen bits it
  is the constant p_j. Exact identity (sign_id, sign_emb):
    Σ_j a_j x_j + Σ_g u_g P_g = Σ_j a_j p_j + Σ_g u_g N_g,   P_g = Σ_{j ∈ g, p_j} a_j,  N_g = Σ_{j ∈ g, ¬p_j} a_j.
  So if P_g ≡ N_g (mod 6) on every block, the form is constant mod 6 on the whole cube {0,1}^G (sign_kill); for the
  counting form a = 1 the identity gives |x| + Σ_g u_g P_g = |p| + Σ_g u_g N_g (sign_cnt), the MOD_q target on
  the cube. Blocks need only a {−1, 0, 1} zero-sum relation (pigeonhole on subset sums) instead of a 0/1 one.
    aP, aN, sign_id, sign_emb, md6_sw_congr, md6_cancel, sign_kill, sign_cnt
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccSignBlk
open LibMod
open LibAccMod2Affine (sw)
open LibAccBlocks (embB fibN swB)

/-- the coefficients on the bits with p_j = true. -/
def aP (p : Nat → Bool) (a : Nat → Nat) (j : Nat) : Nat := cond (p j) (a j) 0

/-- the coefficients on the bits with p_j = false. -/
def aN (p : Nat → Bool) (a : Nat → Nat) (j : Nat) : Nat := cond (p j) 0 (a j)

theorem sign_id (a : Nat → Nat) (p e : Nat → Bool) : ∀ n,
    sw a (fun j => xor (p j) (e j)) n + sw (aP p a) e n = sw a p n + sw (aN p a) e n
  | 0 => rfl
  | n + 1 => by
    show sw a (fun j => xor (p j) (e j)) n + cond (xor (p n) (e n)) (a n) 0
        + (sw (aP p a) e n + cond (e n) (cond (p n) (a n) 0) 0)
      = sw a p n + cond (p n) (a n) 0 + (sw (aN p a) e n + cond (e n) (cond (p n) 0 (a n)) 0)
    have ih := sign_id a p e n
    generalize sw a (fun j => xor (p j) (e j)) n = X at ih ⊢
    generalize sw (aP p a) e n = Y at ih ⊢
    generalize sw a p n = Z at ih ⊢
    generalize sw (aN p a) e n = W at ih ⊢
    generalize a n = A
    cases p n <;> cases e n
    · show X + Y = Z + W
      exact ih
    · show X + A + Y = Z + (W + A)
      rw [show X + A + Y = (X + Y) + A by lib_nat, ih]
      lib_nat
    · show X + A + Y = Z + A + W
      rw [show X + A + Y = (X + Y) + A by lib_nat, ih]
      lib_nat
    · show X + (Y + A) = Z + A + W
      rw [show X + (Y + A) = (X + Y) + A by lib_nat, ih]
      lib_nat

/-- **The identity on the block cube.** -/
theorem sign_emb (D : Nat → Bool) (β : Nat → Nat) (a : Nat → Nat) (p : Nat → Bool) (n G : Nat)
    (hb : ∀ j, j < n → D j = true → β j < G) (u : Nat → Bool) :
    sw a (fun j => xor (p j) (embB D β u j)) n + sw (fibN D β (aP p a) n) u G
      = sw a p n + sw (fibN D β (aN p a) n) u G := by
  have h := sign_id a p (embB D β u) n
  rw [swB D β (aP p a) u G n hb, swB D β (aN p a) u G n hb] at h
  exact h

theorem md6_sw_congr (f f' : Nat → Nat) (u : Nat → Bool) : ∀ G, (∀ g, g < G → md 6 (f g) = md 6 (f' g)) →
    md 6 (sw f u G) = md 6 (sw f' u G)
  | 0, _ => rfl
  | G + 1, h => by
    show md 6 (sw f u G + cond (u G) (f G) 0) = md 6 (sw f' u G + cond (u G) (f' G) 0)
    rw [md_add (by decide : 0 < 6) (sw f u G), md_add (by decide : 0 < 6) (sw f' u G),
      md6_sw_congr f f' u G (fun g hg => h g (Nat.lt_succ_of_lt hg))]
    cases u G
    · rfl
    · show md 6 (md 6 (sw f' u G) + md 6 (f G)) = md 6 (md 6 (sw f' u G) + md 6 (f' G))
      rw [h G (Nat.lt_succ_self G)]

theorem md6_cancel (A B C B' : Nat) (e : A + B = C + B') (hb : md 6 B = md 6 B') : md 6 A = md 6 C := by
  have e1 : md 6 (A + B + 5 * B) = md 6 (C + B' + 5 * B) := by rw [e]
  have e2 : md 6 (C + B' + 5 * B) = md 6 (C + B' + 5 * B') := by
    rw [md_add (by decide : 0 < 6) (C + B') (5 * B), md_add (by decide : 0 < 6) (C + B') (5 * B'),
      md_mul (by decide : 0 < 6) 5 B, md_mul (by decide : 0 < 6) 5 B', hb]
  rw [e2, show A + B + 5 * B = A + 6 * B by lib_nat, show C + B' + 5 * B' = C + 6 * B' by lib_nat,
    md_add_mul (by decide : 0 < 6), md_add_mul (by decide : 0 < 6)] at e1
  exact e1

/-- **Signed blocks with P_g ≡ N_g (mod 6) make the form constant mod 6 on the whole cube.** -/
theorem sign_kill (D : Nat → Bool) (β : Nat → Nat) (a : Nat → Nat) (p : Nat → Bool) (n G : Nat)
    (hb : ∀ j, j < n → D j = true → β j < G)
    (hk : ∀ g, g < G → md 6 (fibN D β (aP p a) n g) = md 6 (fibN D β (aN p a) n g)) (u : Nat → Bool) :
    md 6 (sw a (fun j => xor (p j) (embB D β u j)) n) = md 6 (sw a p n) :=
  md6_cancel _ _ _ _ (sign_emb D β a p n G hb u) (md6_sw_congr _ _ u G hk)

/-- **The count on the cube: |x| + Σ_g u_g P_g = |p| + Σ_g u_g N_g.** -/
theorem sign_cnt (D : Nat → Bool) (β : Nat → Nat) (p : Nat → Bool) (n G : Nat)
    (hb : ∀ j, j < n → D j = true → β j < G) (u : Nat → Bool) :
    sw (fun _ => 1) (fun j => xor (p j) (embB D β u j)) n + sw (fibN D β (aP p (fun _ => 1)) n) u G
      = sw (fun _ => 1) p n + sw (fibN D β (aN p (fun _ => 1)) n) u G :=
  sign_emb D β (fun _ => 1) p n G hb u

end LibAccSignBlk

#print axioms LibAccSignBlk.sign_id
#print axioms LibAccSignBlk.sign_emb
#print axioms LibAccSignBlk.md6_sw_congr
#print axioms LibAccSignBlk.md6_cancel
#print axioms LibAccSignBlk.sign_kill
#print axioms LibAccSignBlk.sign_cnt
