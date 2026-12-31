/-
  T330 piece 3274. found/Pnp3274 -- chain 3, step C3-7 s4 (18t-7a): every prime of the seed condition is covered. A
  number q >= 1 with q + 1 prime is either 1 (the prime 2) or k m = 2(m + 1) for some m (prime_cases, by window 4's
  odd_k). So a seed family Fs that meets SeedOK at q = 1 and at every q = k m in the list meets the hypothesis hFs of
  ff_consts (AccSatConsts) for the whole list (hFs_of); the two cases are exactly front_seedOK2 (Pnp3273) and
  front_seedOK (Pnp3264).
    * prime_cases, hFs_of.
  CIC dependence: none.
-/
import lib.acc.AccSatConsts
namespace Found.Pnp3274
set_option autoImplicit false

/-- **a prime minus one is 1 or of the form k m.** -/
theorem prime_cases (q : Nat) (h1 : 1 <= q) (hp : LibZp.Prime1 q) :
    q = 1 \/ Exists fun m : Nat => q = LibEulerCrit.k m :=
  match q, h1, hp with
  | 1, _, _ => Or.inl rfl
  | k + 2, _, hp => Or.inr (LibAccClosedField.odd_k k hp)

/-- **the seed hypothesis of ff_consts from the two cases.** -/
theorem hFs_of (P : List Nat) (hP : forall q, LibAccMixedSeeds.MemN q P -> 1 <= q /\ LibZp.Prime1 q)
    (Fs : Nat -> List (List (List Nat))) (e B t : Nat)
    (h1 : LibAccMixedSeeds.MemN 1 P -> LibAccMixedSeeds.SeedOK e B t (Fs 1) 1)
    (hk : forall m, LibAccMixedSeeds.MemN (LibEulerCrit.k m) P ->
      LibAccMixedSeeds.SeedOK e B t (Fs (LibEulerCrit.k m)) (LibEulerCrit.k m)) :
    forall q, LibAccMixedSeeds.MemN q P -> LibAccMixedSeeds.SeedOK e B t (Fs q) q := by
  intro q hq
  match prime_cases q (hP q hq).1 (hP q hq).2 with
  | Or.inl e1 => rw [e1]; rw [e1] at hq; exact h1 hq
  | Or.inr ⟨m, em⟩ => rw [em]; rw [em] at hq; exact hk m hq

end Found.Pnp3274

#print axioms Found.Pnp3274.prime_cases
#print axioms Found.Pnp3274.hFs_of
