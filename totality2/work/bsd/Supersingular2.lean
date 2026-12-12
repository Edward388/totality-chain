/-
  bsd/Supersingular2.lean — T39 cycle 63: Σ_x (x³ + Dx | p) counts to p at p ≡ 3 (mod 4) (piece 3).

  Lean 4 core plus bsd/Supersingular (leg_pair), bsd/Reflect (pair_count), lib/Semi (lib_nat).
  For every D (D = p − D₀ gives x³ − D₀x) and p = 4n + 3 prime:
    legV_congr   legV depends only on the residue
    neg_cong     a + b = p ⇒ b ≡ −a
    odd_f        a + b = p ⇒ f(b) ≡ −f(a),   f(x) = x³ + Dx
    sum_leg      Σ_{x<p} legV(f(x)) = p,  i.e.  Σ_x (1 + (f(x)|p)) = p,  Σ_x (f(x)|p) = 0
  With the square count #{y : y² ≡ c} = legV(c) this is #E(F_p) = p + 1, a_p = 0.
-/
import bsd.Supersingular
import bsd.Reflect

namespace Supersingular2
open FTAChain FrobChain QRChain ESChain Supersingular Reflect

theorem legV_congr (m' d d' : Nat) (h : rem (m' + 1) d = rem (m' + 1) d') :
    legV (m' + 1) d = legV (m' + 1) d' := by
  have hb : legB (m' + 1) d = legB (m' + 1) d' := by
    have i1 := legB_iff m' d
    have i2 := legB_iff m' d'
    rw [h] at i1
    cases e1 : legB (m' + 1) d with
    | true => exact (i2.mpr (i1.mp e1)).symm
    | false =>
      cases e2 : legB (m' + 1) d' with
      | false => rfl
      | true => rw [i1.mpr (i2.mp e2)] at e1; exact Bool.noConfusion e1
  unfold legV; rw [h, hb]

theorem neg_cong (h a b : Nat) (e : a + b = h + h + 1) :
    rem (h + h + 1) b = rem (h + h + 1) ((h + h) * a) := by
  apply rem_cancel_add (h + h) _ _ a
  have z1 : rem (h + h + 1) (b + a) = 0 :=
    rem_zero_of_dv _ _ ⟨1, by rw [Nat.add_comm b a, e]; lib_nat⟩
  have z2 : rem (h + h + 1) ((h + h) * a + a) = 0 :=
    rem_zero_of_dv _ _ ⟨a, by lib_nat⟩
  rw [z1, z2]

theorem odd_f (h D a b : Nat) (hp : Pr (h + h + 1)) (e : a + b = h + h + 1) :
    rem (h + h + 1) (b * b * b + D * b) = rem (h + h + 1) ((h + h) * (a * a * a + D * a)) := by
  have rb := neg_cong h a b e
  have s1 : rem (h + h + 1) (b * b * b + D * b)
      = rem (h + h + 1) (((h + h) * a) * ((h + h) * a) * ((h + h) * a) + D * ((h + h) * a)) :=
    rem_add_congr2 (h + h) _ _ _ _
      (rem_mul_congr2 (h + h) _ _ _ _ (rem_mul_congr2 (h + h) _ _ _ _ rb rb) rb)
      (rem_mul_congr' (h + h) _ _ D rb)
  have e2 : ((h + h) * a) * ((h + h) * a) * ((h + h) * a) + D * ((h + h) * a)
      = ((h + h) * (h + h)) * ((h + h) * (a * a * a)) + (h + h) * (D * a) := by lib_nat
  have s2 : rem (h + h + 1) (((h + h) * (h + h)) * ((h + h) * (a * a * a)))
      = rem (h + h + 1) ((h + h) * (a * a * a)) := by
    rw [rem_mul_congr (h + h) _ 1 _ ((neg_sq' h hp).trans (rem_one _ (hh_pos h hp)).symm), Nat.one_mul]
  rw [s1, e2, rem_add_congr (h + h) _ _ _ s2]
  have e3 : (h + h) * (a * a * a) + (h + h) * (D * a) = (h + h) * (a * a * a + D * a) := by lib_nat
  rw [e3]

/-- **Σ_x legV(x³ + Dx) = p** at every prime p ≡ 3 (mod 4), every D. -/
theorem sum_leg (n D : Nat) (hp : Pr ((n + n + 1) + (n + n + 1) + 1)) :
    sumTo ((n + n + 1) + (n + n + 1) + 1) (fun x => legV ((n + n + 1) + (n + n + 1) + 1) (x * x * x + D * x))
      = (n + n + 1) + (n + n + 1) + 1 := by
  let h := n + n + 1
  show sumTo (h + h + 1) (fun x => legV (h + h + 1) (x * x * x + D * x)) = h + h + 1
  apply pair_count (h + h)
  · show legV (h + h + 1) (0 * 0 * 0 + D * 0) = 1
    have z : rem (h + h + 1) (0 * 0 * 0 + D * 0) = rem (h + h + 1) 0 := by rw [Nat.mul_zero, Nat.mul_zero]
    rw [legV_congr (h + h) _ _ z]
    unfold legV
    rw [rem_of_lt (h + h) 0 (Nat.zero_lt_succ _)]
    rfl
  · intro a b e _ _
    show legV (h + h + 1) (a * a * a + D * a) + legV (h + h + 1) (b * b * b + D * b) = 2
    rw [legV_congr (h + h) _ _ (odd_f h D a b hp e)]
    exact leg_pair n _ hp

end Supersingular2

#print axioms Supersingular2.legV_congr
#print axioms Supersingular2.neg_cong
#print axioms Supersingular2.odd_f
#print axioms Supersingular2.sum_leg
