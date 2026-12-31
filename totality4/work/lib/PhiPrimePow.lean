/-
  lib/PhiPrimePow.lean — T46 shared library, cycle 205: φ(q^{e+1}) = q^{e+1} − q^e   (q prime).

    S_one            Σ_{k≤n} 1 = n
    S_split          Σ [gcd = 1] + Σ [gcd ≠ 1] = n
    phi_prime_pow    q prime ⇒ φ(q^{e+1}) + q^e = q^{e+1}     (subtraction-free form)
    tests: φ(81) = 54, φ(32) = 16
  Lean 4 core only, no axioms.
-/
import lib.GcdCount
import lib.GaussPhi
import lib.PrimePow

namespace LibPhiPP
open LibTern2 LibBlock LibFastGcd LibPhi LibGcdCount LibPrimePow LibBoolNat

theorem S_one : ∀ n, S n (fun _ => 1) = n
  | 0 => rfl
  | n + 1 => by show sR n (fun _ => 1) + 1 = n + 1; rw [show sR n (fun _ => 1) = S n (fun _ => 1) from rfl, S_one n]

theorem S_split (N n : Nat) :
    S n (fun k => cond (Nat.beq (fgcd k N) 1) 1 0) + S n (fun k => cond (Nat.beq (fgcd k N) 1) 0 1) = n := by
  unfold S
  rw [← LibGaussPhi.sR_add_fn]
  rw [sR_ext _ (fun _ => 1) (fun i => by show cond (Nat.beq (fgcd (i + 1) N) 1) 1 0 + cond (Nat.beq (fgcd (i + 1) N) 1) 0 1 = 1; cases Nat.beq (fgcd (i + 1) N) 1 <;> rfl) n]
  exact S_one n

theorem phi_prime_pow {q : Nat} (hq : Prime q) (e : Nat) : phi (q ^ (e + 1)) + q ^ e = q ^ (e + 1) := by
  have hq0 : 0 < q := Nat.lt_trans (Nat.lt_succ_self 0) hq.1
  generalize hN : q ^ (e + 1) = N
  have hNq : N = q * q ^ e := by rw [← hN]; show q ^ e * q = q * q ^ e; lib_nat
  have hp : phi N = S N (fun k => cond (Nat.beq (fgcd k N) 1) 1 0) := phi_eq_S N N
  have hg : ∀ k, ¬ q ∣ k → cond (Nat.beq (fgcd k N) 1) 0 1 = 0 := by
    intro k hk
    have : fgcd k N = 1 := by
      rw [← hN]; exact cop_pow hq hk (e + 1) _ (fgcd_dvd_right _ _) (fgcd_dvd_left _ _)
    rw [this]; rfl
  have hb := block_sum hq0 _ hg (q ^ e)
  rw [← hNq] at hb
  have hm : S (q ^ e) (fun j => cond (Nat.beq (fgcd (q * j) N) 1) 0 1) = q ^ e := by
    refine Eq.trans ?_ (S_one (q ^ e))
    apply sR_ext; intro i
    show cond (Nat.beq (fgcd (q * (i + 1)) N) 1) 0 1 = 1
    cases h : Nat.beq (fgcd (q * (i + 1)) N) 1
    · rfl
    · exfalso
      have h1 := beq_eq h
      have hd : q ∣ fgcd (q * (i + 1)) N := dvd_fgcd ⟨i + 1, rfl⟩ ⟨q ^ e, hNq⟩
      rw [h1] at hd
      have := LibGcd.dvd_one' hd
      rw [this] at hq; exact Nat.lt_irrefl 1 hq.1
  have hs := S_split N N
  rw [hb, hm, ← hp] at hs
  exact hs

example : phi 81 = 54 := by decide
example : phi 32 = 16 := by decide

end LibPhiPP

#print axioms LibPhiPP.S_split
#print axioms LibPhiPP.phi_prime_pow

#print axioms LibPhiPP.S_one
