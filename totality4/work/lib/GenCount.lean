/-
  lib/GenCount.lean — T46 shared library, cycle 192: generator criterion and count — a^j has order N ⇔ gcd(j, N) = 1, and there are φ(N) of them.

    coprime_of_gen     IsOrd a N, IsOrd (a^j) N ⇒ gcd(j, N) = 1
    gen_count          Σ_{j<N} [gcd(j, N) = 1] = φ(N)   (N ≥ 2; j = 0 and j = N both have gcd = N ≠ 1)
  (If a primitive root g exists, the generators are g^j with gcd(j, p−1) = 1 — exactly φ(p − 1) of them.)
  Lean 4 core only, no axioms.
-/
import lib.OrdPow
import lib.GcdCount
import lib.NatSub

namespace LibGenCount
open LibSemi LibOrd LibFastGcd LibDivSum LibOrdPow LibPhi LibTern2 LibBlock LibGcdCount LibBoolNat

variable {R : Type} (K : CSemi R)

theorem coprime_of_gen {a : R} {N j : Nat} (ho : IsOrd K a N) (hg : IsOrd K (pw K a j) N) : fgcd j N = 1 := by
  have h1 := ord_pow_gcd K ho (j := j)
  have e := ord_unique K hg h1
  -- N = N / g ⇒ g = 1
  have hN := ho.1
  have hgp := fgcd_pos (a := j) hN
  have es := cof_spec hgp (fgcd_dvd_right j N)
  generalize fgcd j N = g at es hgp e ⊢
  rw [← e] at es
  exact LibBurnside.nat_cancel hN _ _ (by rw [show g * N = N * g by lib_nat]; rw [show N * g = g * N by lib_nat, es]; lib_nat)

theorem sR_front (f : Nat → Nat) : ∀ M, sR (M + 1) f = f 0 + sR M (fun i => f (i + 1))
  | 0 => by show 0 + f 0 = f 0 + 0; lib_nat
  | M + 1 => by
    show sR (M + 1) f + f (M + 1) = f 0 + (sR M (fun i => f (i + 1)) + f (M + 1))
    rw [sR_front f M]; lib_nat

theorem gcd_self_zero {N : Nat} (hN : 0 < N) : fgcd 0 N = N ∧ fgcd N N = N :=
  ⟨LibGcdMul.gcd_eq_of hN (LibGcd.dvd_zero' N) (LibGcd.dvd_refl' N) (fun _ _ h => h),
   LibGcdMul.gcd_eq_of hN (LibGcd.dvd_refl' N) (LibGcd.dvd_refl' N) (fun _ _ h => h)⟩

theorem gen_count {N : Nat} (hN : 2 ≤ N) :
    sR N (fun j => cond (Nat.beq (fgcd j N) 1) 1 0) = phi N := by
  have hN0 : 0 < N := Nat.lt_of_lt_of_le (by decide) hN
  have ⟨g0, gN⟩ := gcd_self_zero hN0
  have hne : Nat.beq N 1 = false := ne_beq (fun e => by rw [e] at hN; exact absurd hN (by decide))
  unfold phi
  rw [phi_eq_S N N]
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, (LibNatSub.sub_add (show 1 ≤ N from hN0)).symm⟩
  rw [sR_front]
  show _ = sR M (fun i => cond (Nat.beq (fgcd (i + 1) (M + 1)) 1) 1 0) + cond (Nat.beq (fgcd (M + 1) (M + 1)) 1) 1 0
  rw [g0, gN, hne]
  show 0 + _ = _ + 0
  rw [Nat.zero_add]; rfl

end LibGenCount

#print axioms LibGenCount.coprime_of_gen
#print axioms LibGenCount.gen_count

#print axioms LibGenCount.sR_front
#print axioms LibGenCount.gcd_self_zero
