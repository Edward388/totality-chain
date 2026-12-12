/-
  lang/GenCubicField — T43, cycle 187: F[∛c] has inverses and no zero divisors over any finite field F, given the Frobenius
  σ(x) = x^Q = (a, ωb, ω²d) with ω³ = 1, ω ≠ 1 (GenCubic.frob3G supplies it).

  Port of CubicField with the base field abstract: cancel, omega2_ne, fixed_scalar, Nm, sigma3, norm_fixed, norm_pw,
  norm_zero, norm_scalar, inverse3 (inverse via F.iv), nozd3.

  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.GenCubic
import lang.FinField

namespace GenCubicField

open FTAChain Frobenius

variable {R : Type} [DecidableEq R] (F : FinField.FF R) (c : R) (Q : Nat) (w : R)

theorem omega2_ne (w : R) (hw3 : F.K.mul w (F.K.mul w w) = F.K.one) (hω : w ≠ F.K.one) : F.K.mul w w ≠ F.K.one := fun e => hω (by
  rw [e, F.K.mul_comm, F.K.one_mul] at hw3; exact hw3)

theorem cancel (u y : R) (hu : u ≠ F.K.one)
    (h : F.K.mul u y = y) : y = F.K.zero := by
  have e : F.K.mul (F.K.add u (F.K.neg F.K.one)) y = F.K.zero := by
    rw [DetChain.right_distrib, h, DetChain.neg_mul_left, F.K.one_mul, F.K.add_neg]
  cases F.nozd _ _ e with
  | inl h1 =>
    exfalso; apply hu
    have := congrArg (fun z => F.K.add z F.K.one) h1
    show u = F.K.one
    have h2 : F.K.add (F.K.add u (F.K.neg F.K.one)) F.K.one = F.K.add F.K.zero F.K.one := this
    rw [F.K.add_assoc, DetChain.add_neg' F.K F.K.one, DetChain.add_zero', F.K.zero_add] at h2
    exact h2
  | inr h2 => exact h2

/-- **σ-fixed elements are scalars.** -/
theorem fixed_scalar (hfrob : ∀ x : R × R × R, pw (GenCubic.R3 F.K c) x Q = (x.1, F.K.mul w x.2.1, F.K.mul (F.K.mul w w) x.2.2)) (hw3 : F.K.mul w (F.K.mul w w) = F.K.one)
    (hω : w ≠ F.K.one) (x : R × R × R)
    (h : pw (GenCubic.R3 F.K c) x Q = x) : x = (x.1, F.K.zero, F.K.zero) := by
  rw [hfrob] at h
  have h2 : F.K.mul w x.2.1 = x.2.1 := congrArg (fun z => z.2.1) h
  have h3 : F.K.mul (F.K.mul w w) x.2.2 = x.2.2 := congrArg (fun z => z.2.2) h
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · exact cancel F _ _ hω h2
    · exact cancel F _ _ (omega2_ne F w hw3 hω) h3

def Nm (x : R × R × R) : R × R × R :=
  (GenCubic.R3 F.K c).mul x ((GenCubic.R3 F.K c).mul (pw (GenCubic.R3 F.K c) x Q) (pw (GenCubic.R3 F.K c) x (Q * Q)))

theorem sigma3 (hfrob : ∀ x : R × R × R, pw (GenCubic.R3 F.K c) x Q = (x.1, F.K.mul w x.2.1, F.K.mul (F.K.mul w w) x.2.2)) (hw3 : F.K.mul w (F.K.mul w w) = F.K.one) (x : R × R × R) :
    pw (GenCubic.R3 F.K c) x (Q * Q * Q) = x := by
  rw [← TwoPower.pwpow, ← TwoPower.pwpow, hfrob, hfrob, hfrob]
  have h3 := hw3
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · show F.K.mul w (F.K.mul w (F.K.mul w x.2.1)) = x.2.1
      rw [show F.K.mul w (F.K.mul w (F.K.mul w x.2.1)) = F.K.mul (F.K.mul w (F.K.mul w w)) x.2.1 by lib_ring, h3, F.K.one_mul]
    · show F.K.mul (F.K.mul w w) (F.K.mul (F.K.mul w w) (F.K.mul (F.K.mul w w) x.2.2)) = x.2.2
      rw [show F.K.mul (F.K.mul w w) (F.K.mul (F.K.mul w w) (F.K.mul (F.K.mul w w) x.2.2))
          = F.K.mul (F.K.mul (F.K.mul w (F.K.mul w w)) (F.K.mul w (F.K.mul w w))) x.2.2 by lib_ring, h3]
      rw [F.K.one_mul, F.K.one_mul]

theorem norm_fixed (hfrob : ∀ x : R × R × R, pw (GenCubic.R3 F.K c) x Q = (x.1, F.K.mul w x.2.1, F.K.mul (F.K.mul w w) x.2.2)) (hw3 : F.K.mul w (F.K.mul w w) = F.K.one) (x : R × R × R) : pw (GenCubic.R3 F.K c) (Nm F c Q x) Q = Nm F c Q x := by
  unfold Nm
  rw [pw_mul, pw_mul, TwoPower.pwpow, TwoPower.pwpow, show Q * Q * Q = Q * Q * Q from rfl, sigma3 F c Q w hfrob hw3]
  lib_ring

theorem norm_pw (x : R × R × R) : pw (GenCubic.R3 F.K c) x (1 + Q + Q * Q) = Nm F c Q x := by
  rw [HasseCM.pw_add', HasseCM.pw_add']
  unfold Nm
  rw [show pw (GenCubic.R3 F.K c) x 1 = x from (GenCubic.R3 F.K c).one_mul x]
  lib_ring

theorem norm_zero (hfrob : ∀ x : R × R × R, pw (GenCubic.R3 F.K c) x Q = (x.1, F.K.mul w x.2.1, F.K.mul (F.K.mul w w) x.2.2)) (hw3 : F.K.mul w (F.K.mul w w) = F.K.one) (Rq : Nat) (hR : Q * Q * Q = (1 + Q + Q * Q) + Rq) (x : R × R × R) (h : Nm F c Q x = (GenCubic.R3 F.K c).zero) : x = (GenCubic.R3 F.K c).zero := by
  rw [← sigma3 F c Q w hfrob hw3 x, hR,
    HasseCM.pw_add', norm_pw, h]
  exact DetChain.zero_mul' (GenCubic.R3 F.K c) _

theorem norm_scalar (hfrob : ∀ x : R × R × R, pw (GenCubic.R3 F.K c) x Q = (x.1, F.K.mul w x.2.1, F.K.mul (F.K.mul w w) x.2.2)) (hw3 : F.K.mul w (F.K.mul w w) = F.K.one) (hω : w ≠ F.K.one) (x : R × R × R) :
    Nm F c Q x = ((Nm F c Q x).1, F.K.zero, F.K.zero) :=
  fixed_scalar F c Q w hfrob hw3 hω _ (norm_fixed F c Q w hfrob hw3 x)

/-- **Inverses in 𝔽_p[∛c].** -/
theorem inverse3 (hfrob : ∀ x : R × R × R, pw (GenCubic.R3 F.K c) x Q = (x.1, F.K.mul w x.2.1, F.K.mul (F.K.mul w w) x.2.2)) (hw3 : F.K.mul w (F.K.mul w w) = F.K.one) (Rq : Nat) (hR : Q * Q * Q = (1 + Q + Q * Q) + Rq) (hω : w ≠ F.K.one) (x : R × R × R) (hx : x ≠ (GenCubic.R3 F.K c).zero) :
    (GenCubic.R3 F.K c).mul x ((GenCubic.R3 F.K c).mul ((GenCubic.R3 F.K c).mul (pw (GenCubic.R3 F.K c) x Q) (pw (GenCubic.R3 F.K c) x (Q * Q))) (F.iv (Nm F c Q x).1, F.K.zero, F.K.zero)) = (GenCubic.R3 F.K c).one := by
  have hs := norm_scalar F c Q w hfrob hw3 hω x
  have hn : (Nm F c Q x).1 ≠ F.K.zero := fun e => hx (norm_zero F c Q w hfrob hw3 Rq hR x (by rw [hs, e]; rfl))
  have hinv := F.iv_mul _ hn
  rw [← (GenCubic.R3 F.K c).mul_assoc, show (GenCubic.R3 F.K c).mul x ((GenCubic.R3 F.K c).mul (pw (GenCubic.R3 F.K c) x Q) (pw (GenCubic.R3 F.K c) x (Q * Q))) = Nm F c Q x from rfl, hs, GenCubic.scal_mul]
  apply Prod.ext
  · show F.K.mul (Nm F c Q x).1 (F.iv (Nm F c Q x).1) = F.K.one; rw [F.K.mul_comm]; exact hinv
  · apply Prod.ext
    · show F.K.mul (Nm F c Q x).1 F.K.zero = F.K.zero; exact DetChain.mul_zero F.K _
    · show F.K.mul (Nm F c Q x).1 F.K.zero = F.K.zero; exact DetChain.mul_zero F.K _

theorem nozd3 (hfrob : ∀ x : R × R × R, pw (GenCubic.R3 F.K c) x Q = (x.1, F.K.mul w x.2.1, F.K.mul (F.K.mul w w) x.2.2)) (hw3 : F.K.mul w (F.K.mul w w) = F.K.one) (Rq : Nat) (hR : Q * Q * Q = (1 + Q + Q * Q) + Rq) (hω : w ≠ F.K.one) : DetChain.NoZD (GenCubic.R3 F.K c) := fun x y e => by
  by_cases hx : x = (GenCubic.R3 F.K c).zero
  · exact Or.inl hx
  · right
    have hi := inverse3 F c Q w hfrob hw3 Rq hR hω x hx
    generalize (GenCubic.R3 F.K c).mul ((GenCubic.R3 F.K c).mul (pw (GenCubic.R3 F.K c) x Q) (pw (GenCubic.R3 F.K c) x (Q * Q))) (F.iv (Nm F c Q x).1, F.K.zero, F.K.zero) = v at hi
    calc y = (GenCubic.R3 F.K c).mul (GenCubic.R3 F.K c).one y := ((GenCubic.R3 F.K c).one_mul y).symm
      _ = (GenCubic.R3 F.K c).mul ((GenCubic.R3 F.K c).mul x v) y := by rw [hi]
      _ = (GenCubic.R3 F.K c).mul v ((GenCubic.R3 F.K c).mul x y) := by lib_ring
      _ = (GenCubic.R3 F.K c).zero := by rw [e]; exact DetChain.mul_zero (GenCubic.R3 F.K c) _

end GenCubicField

#print axioms GenCubicField.omega2_ne
#print axioms GenCubicField.cancel
#print axioms GenCubicField.fixed_scalar
#print axioms GenCubicField.Nm
#print axioms GenCubicField.sigma3
#print axioms GenCubicField.norm_fixed
#print axioms GenCubicField.norm_pw
#print axioms GenCubicField.norm_zero
#print axioms GenCubicField.norm_scalar
#print axioms GenCubicField.inverse3
#print axioms GenCubicField.nozd3
