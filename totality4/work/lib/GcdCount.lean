/-
  lib/GcdCount.lean — T46 shared library, cycle 189: #{k ≤ n : gcd(k, n) = d} = φ(n/d)   (n = d m).

    cntD n d          Σ_{k=1}^{n} [gcd(k, n) = d]
    phi_eq_S          φ(m) = Σ_{j=1}^{m} [gcd(j, m) = 1]
    cntD_eq           d, m > 0 ⇒ cntD (d m) d = φ(m)       (BlockSum + GcdMul)
  Lean 4 core only, no axioms.
-/
import lib.BlockSum
import lib.GcdMul
import lib.Totient

namespace LibGcdCount
open LibMod LibTern2 LibBlock LibFastGcd LibGcdMul LibPhi LibBoolNat

def cntD (n d : Nat) : Nat := S n (fun k => cond (Nat.beq (fgcd k n) d) 1 0)

theorem phi_eq_S (m : Nat) : ∀ k, cntUp m k = S k (fun j => cond (Nat.beq (fgcd j m) 1) 1 0)
  | 0 => rfl
  | k + 1 => by
    show cntUp m k + _ = sR k _ + _
    rw [phi_eq_S m k]; rfl

theorem cntD_eq {d m : Nat} (hd : 0 < d) (hm : 0 < m) : cntD (d * m) d = phi m := by
  unfold cntD phi
  rw [phi_eq_S m m]
  rw [block_sum hd _ (fun k hk => by
    cases h : Nat.beq (fgcd k (d * m)) d
    · rfl
    · exfalso; apply hk; rw [← beq_eq h]; exact fgcd_dvd_left _ _) m]
  apply sR_ext; intro j
  show cond (Nat.beq (fgcd (d * (j + 1)) (d * m)) d) 1 0 = cond (Nat.beq (fgcd (j + 1) m) 1) 1 0
  rw [gcd_mul_left hd hm]
  cases h : Nat.beq (fgcd (j + 1) m) 1
  · have hne : fgcd (j + 1) m ≠ 1 := beq_ne h
    have : Nat.beq (d * fgcd (j + 1) m) d = false := ne_beq (fun e => hne
      (LibBurnside.nat_cancel hd _ _ (by rw [show fgcd (j + 1) m * d = d * fgcd (j + 1) m by lib_nat, e]; lib_nat)))
    rw [this]
  · rw [beq_eq h, show d * 1 = d by lib_nat, LibMod.beq_self]

example : cntD (4 * 9) 4 = phi 9 := by decide

end LibGcdCount

#print axioms LibGcdCount.cntD_eq

#print axioms LibGcdCount.phi_eq_S
