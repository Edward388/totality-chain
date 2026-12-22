/-
  lib/acc/AccLocDiag.lean — T46 shared library, P vs NP cell 5' (round 60, new construction): the local diagonal target.
  Design (made to avoid the block-sum walls): D = AND over m+1 blocks of b bits of one hard function g, so D has a
  local upper bound (one gate per block, as AccPadLocal), while its lower bound is not a count but g's own hardness:
  fixing every block but the first to an accepting assignment turns any oracle formula for D into one for g with no
  more leaves and one more level of depth (diag_restrict). The window (ld_need): with N = (m+1)·b, b = N^{2/c}, g in
  Σ2-time b^a and Σ3SAT of ACC0 size ℓ^k, the hypothesis gives D size N^{1+(2/c)(ak−1)}; refuting D's lower bound
  N^{1+δ} (2h = c(1+δ) for g's exponent h) needs 2ak < cδ + 2, which forces a·k < h: g must be outside ACC0 size
  b^{ak} while in Σ2-time b^a, for the same k as the hypothesis — the original question at a smaller length (W3).
    gAll, gAll_congr, vmap_rng       the target and its congruences
    diag_restrict                    lower bound transfer from D to g
    ld_need                          the window forces a·k < h
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSig3OF
import lib.acc.AccPadLocal
import lib.acc.AccNofInAccD

namespace LibAccLocDiag
open LibAccMagLocal LibAccLocGen LibAccPadLocal LibAccBinCnf LibAccNechOF LibAccMagDnf2

/-- the AND of g over m blocks of b bits. -/
def gAll (g : List Bool → Bool) (b : Nat) : (Nat → Bool) → Nat → Bool
  | _, 0 => true
  | x, m + 1 => g (vmap x (rngFrom 0 b)) && gAll g b (fun t => x (t + b)) m

theorem vmap_rng (x y : Nat → Bool) : ∀ a k, (∀ t, a ≤ t → t < a + k → x t = y t) →
    vmap x (rngFrom a k) = vmap y (rngFrom a k)
  | _, 0, _ => rfl
  | a, k + 1, h => by
    show x a :: vmap x (rngFrom (a + 1) k) = y a :: vmap y (rngFrom (a + 1) k)
    rw [h a (Nat.le_refl a) (Nat.lt_of_lt_of_le (Nat.lt_succ_self a) (Nat.succ_le_succ (Nat.le_add_right a k))),
      vmap_rng x y (a + 1) k (fun t h1 h2 => h t (Nat.le_of_succ_le h1) (by
        have e : a + 1 + k = a + (k + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 k]
        rw [← e]; exact h2))]

theorem gAll_congr (g : List Bool → Bool) (b : Nat) : ∀ m (x y : Nat → Bool), (∀ t, x t = y t) → gAll g b x m = gAll g b y m
  | 0, _, _, _ => rfl
  | m + 1, x, y, h => by
    show (g (vmap x (rngFrom 0 b)) && gAll g b (fun t => x (t + b)) m) = (g (vmap y (rngFrom 0 b)) && gAll g b (fun t => y (t + b)) m)
    rw [vmap_rng x y 0 b (fun t _ _ => h t), gAll_congr g b m _ _ (fun t => h (t + b))]

theorem blt_ge : ∀ t b : Nat, Nat.blt (t + b) b = false
  | t, 0 => by cases t <;> rfl
  | t, b + 1 => (blt_ge t b : Nat.blt (t + b) b = false)

def rho (b : Nat) (z : Nat → Bool) (j : Nat) : Bool ⊕ Nat := cond (Nat.blt j b) (.inr j) (.inl (z j))

theorem fill_lt (b : Nat) (z x : Nat → Bool) (t : Nat) (h : t < b) : fillB x (rho b z t) = x t := by
  show fillB x (cond (Nat.blt t b) (.inr t) (.inl (z t))) = x t
  rw [LibAccNofInAccD.blt_lt t b h]; rfl

theorem fill_ge (b : Nat) (z x : Nat → Bool) (t : Nat) : fillB x (rho b z (t + b)) = z (t + b) := by
  show fillB x (cond (Nat.blt (t + b) b) (.inr (t + b)) (.inl (z (t + b)))) = z (t + b)
  rw [blt_ge]; rfl

/-- **Lower bound transfer.** An oracle formula for D on m+1 blocks gives one for g on the first block with no more
    leaves and one more level of depth, once the other blocks have an accepting assignment z. -/
theorem diag_restrict (g : List Bool → Bool) (b m : Nat) (z : Nat → Bool)
    (hz : gAll g b (fun t => z (t + b)) m = true) (O : List Bool → Bool) (F : OF)
    (hF : ∀ x, evO O x F = gAll g b x (m + 1)) :
    (∀ x, evO O x (LibAccSig3OF.subst (rho b z) F) = g (vmap x (rngFrom 0 b))) ∧
    lvO (LibAccSig3OF.subst (rho b z) F) ≤ lvO F ∧
    (∀ W D, okO W D F → okO W (D + 1) (LibAccSig3OF.subst (rho b z) F)) := by
  refine ⟨fun x => ?_, LibAccSig3OF.lv_subst _ F, fun W D h => LibAccSig3OF.ok_subst _ W D F h⟩
  rw [LibAccSig3OF.ev_subst, hF]
  show (g (vmap (fun j => fillB x (rho b z j)) (rngFrom 0 b)) &&
      gAll g b (fun t => fillB x (rho b z (t + b))) m) = g (vmap x (rngFrom 0 b))
  rw [vmap_rng _ x 0 b (fun t _ h2 => fill_lt b z x t (by rw [Nat.zero_add] at h2; exact h2)),
    gAll_congr g b m _ (fun t => z (t + b)) (fun t => fill_ge b z x t), hz]
  cases g (vmap x (rngFrom 0 b)) <;> rfl

/-- **The window forces a·k < h.** Scaled exponents: 2ak < cδ + 2 (hypothesis size below D's lower bound) with
    2h = c(1 + δ) (g's lower-bound exponent) and c ≥ 2 give a·k < h. -/
theorem ld_need (a k c δ h : Nat) (hc : 2 ≤ c) (hwin : 2 * (a * k) < c * δ + 2) (hh : 2 * h = c + c * δ) :
    a * k < h := by
  have h1 : c * δ + 2 ≤ c + c * δ := by rw [Nat.add_comm c]; exact Nat.add_le_add_left hc _
  have h2 : 2 * (a * k) < 2 * h := Nat.lt_of_lt_of_le hwin (Nat.le_trans h1 (Nat.le_of_eq hh.symm))
  match Nat.lt_or_ge (a * k) h with
  | Or.inl hl => exact hl
  | Or.inr hg => exact absurd (Nat.lt_of_lt_of_le h2 (Nat.mul_le_mul_left 2 hg)) (Nat.lt_irrefl _)

end LibAccLocDiag

#print axioms LibAccLocDiag.vmap_rng
#print axioms LibAccLocDiag.gAll_congr
#print axioms LibAccLocDiag.blt_ge
#print axioms LibAccLocDiag.fill_lt
#print axioms LibAccLocDiag.fill_ge
#print axioms LibAccLocDiag.diag_restrict
#print axioms LibAccLocDiag.ld_need
