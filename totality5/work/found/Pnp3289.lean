/-
  T330 piece 3289. found/Pnp3289 -- H67 route (i), MagU piece U3c-5a: a polynomial test for "the table length is a
  power of two". With the capped power pwC c m of Pnp2194 (min (c, 2^m), one program by cf_pwC whatever m is), the
  test Nat.beq (pwC (T + 1) m) T is a Boolean program when T + 1 is polynomially bounded (bf_isPow), and it is true
  exactly when pow2 m = T (isPow_iff).
    * bf_isPow, isPow_iff.
  CIC dependence: none.
-/
import found.Pnp2194
import found.Owf120
import found.Owf71
namespace Found.Pnp3289
set_option autoImplicit false
open Found.Pnp23 (tr)
open Found.Pnp3 (PE pe)
open Found.Pnp9 (pow2)
open Found.Owf219 (CompF)
open Found.Pnp1010 (BF bf_beq)
open Found.Pnp2194 (pwC pw_le pw_gt cf_pwC)

/-- **the power-of-two test is a Boolean program.** -/
theorem bf_isPow (R : List Bool -> Prop) (Tz mz : List Bool -> Nat) (cT : CompF R (fun z => tr (Tz z)))
    (cT1 : CompF R (fun z => tr (Tz z + 1))) (cm : CompF R (fun z => tr (mz z))) (P : PE)
    (hb : forall z, R z -> Tz z + 1 <= pe P z.length) :
    BF R (fun z => Nat.beq (pwC (Tz z + 1) (mz z)) (Tz z)) :=
  bf_beq R _ Tz (cf_pwC R (fun z => Tz z + 1) mz cT1 cm P hb) cT

theorem isPow_iff (T m : Nat) : Nat.beq (pwC (T + 1) m) T = true <-> pow2 m = T := by
  rw [Found.Owf120.pow2_pow]
  constructor
  · intro h
    have e := Found.Owf71.beq_true _ _ h
    cases Nat.lt_or_ge (T + 1) (2 ^ m) with
    | inl hg =>
      rw [pw_gt (T + 1) m hg] at e
      exact absurd e (fun q => Nat.succ_ne_self T q)
    | inr hl =>
      rw [pw_le (T + 1) m hl] at e
      exact e
  · intro h
    rw [pw_le (T + 1) m (Nat.le_trans (Nat.le_of_eq h) (Nat.le_succ T)), h]
    exact Found.Pnp20.beq_refl' T

end Found.Pnp3289

#print axioms Found.Pnp3289.bf_isPow
#print axioms Found.Pnp3289.isPow_iff
