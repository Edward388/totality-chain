/-
  lib/OrdPow.lean — T46 shared library, cycle 191: order of a power ord(a^j) = N / gcd(j, N).

    ord_pow_gcd     IsOrd a N ⇒ IsOrd (a^j) (N / gcd(j, N))      (N / g is LibDivSum.cof)
    gen_iff         the direction of IsOrd (a^j) N ↔ gcd(j, N) = 1: gcd = 1 ⇒ IsOrd (a^j) N
  (basis for the count φ(N) of primitive roots.)
  Lean 4 core only, no axioms.
-/
import lib.GcdMul
import lib.DivSum
import lib.OrdLift

namespace LibOrdPow
open LibSemi LibOrd LibFastGcd LibGcdMul LibDivSum LibGcd

variable {R : Type} (K : CSemi R)

/-- **ord(a^j) = N / gcd(j, N).** -/
theorem ord_pow_gcd {a : R} {N j : Nat} (ho : IsOrd K a N) :
    IsOrd K (pw K a j) (cof N (fgcd j N)) := by
  have hN := ho.1
  have hg := fgcd_pos (a := j) hN
  -- N = g · m, j = g · j', gcd(j', m) = 1
  have em := cof_spec hg (fgcd_dvd_right j N)
  obtain ⟨j', hj'⟩ := fgcd_dvd_left j N
  have hm : 0 < cof N (fgcd j N) := cof_pos hN hg (fgcd_dvd_right j N)
  have hgm := gcd_mul_left hg hm (j := j')
  generalize hG : fgcd j N = g at em hj' hg hm hgm
  generalize hM : cof N g = m at em hm hgm ⊢
  have h3 : fgcd (g * j') (g * m) = g := by rw [← hj', em]; exact hG
  have hc1 : fgcd j' m = 1 :=
    LibBurnside.nat_cancel hg _ _ (by rw [show fgcd j' m * g = g * fgcd j' m by lib_nat, ← hgm, h3]; lib_nat)
  have hcop : ∀ d, d ∣ m → d ∣ j' → d = 1 := fun d d1 d2 => by
    have := dvd_fgcd d2 d1; rw [hc1] at this; exact dvd_one' this
  refine ⟨hm, ?_, ?_⟩
  · -- (a^j)^m = a^(g j' m) = (a^N)^{j'} = 1
    rw [← pw_mul, show j * m = N * j' by rw [hj', ← em]; lib_nat, pw_mul, ho.2.1, one_pw]
  · intro i hi him e
    rw [← pw_mul] at e
    have hdv := (ord_dvd K ho _).1 e
    -- g m ∣ g j' i ⇒ m ∣ j' i ⇒ m ∣ i
    rw [← em, hj', show g * j' * i = g * (i * j') by lib_nat] at hdv
    have := gauss hcop (LibOrdLift.cancel_dvd hg hdv)
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (le_of_dvd' hi this) him)

/-- If gcd(j, N) = 1 then a^j also has order N. -/
theorem gen_of_coprime {a : R} {N j : Nat} (ho : IsOrd K a N) (h1 : fgcd j N = 1) : IsOrd K (pw K a j) N := by
  have := ord_pow_gcd K ho (j := j)
  rw [h1] at this
  have e : cof N 1 = N := by
    have h := cof_spec (Nat.lt_succ_self 0) (one_dvd' N)
    generalize cof N 1 = c at h ⊢
    calc c = 1 * c := by lib_nat
      _ = N := h
  rw [e] at this; exact this

end LibOrdPow

#print axioms LibOrdPow.ord_pow_gcd
#print axioms LibOrdPow.gen_of_coprime
