/-
  lib/acc/AccEwBlow.lean — T46 shared library, P vs NP cell 4 (A3-EW), attack A3 on the NP block: what the
  Beigel–Tarui route gives in the linear regime of AccEwPad.LinSat. An ACC0 circuit of size s becomes SYM∘AND of size
  2^((log s)^D) (D ≥ 2 from depth and moduli). In the linear regime log s = p·ℓ/q, so with L = log s:
    bt_blowup   (D = D'+1) q^D ≤ p^D·ℓ^D' ⇒ q^D·ℓ ≤ (p·ℓ)^D, i.e. ℓ ≤ (log s)^D: the SYM∘AND table already has 2^ℓ or more
                entries, the size of the whole truth table, so this route gives no savings there
    bt_poly     in the sub-exponential regime (log s)^D ≤ ℓ^δ' the same table stays below 2^ℓ: if L^D ≤ m and m < ℓ then
                the table exponent is below ℓ (the regime cell 3 covers, sat_dec)
    deg_route   the degree measure instead of size: a polynomial of degree e on ℓ variables has at most
                Σ_{i ≤ e} C(ℓ, i) ≤ (ℓ + 1)^e monomials; with e = (log s)^D' this is the next quantity to bound for
                LinSat (stated: monomials (ℓ+1)^e < 2^ℓ once e·log₂(ℓ+1) < ℓ, proved here for the integer form
                (ℓ+1)^e ≤ 2^(e·b) when ℓ + 1 ≤ 2^b)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEwPad

namespace LibAccEwBlow
open LibAccEwParam

/-- **The table exponent reaches ℓ in the linear regime** (D = D' + 1). -/
theorem bt_blowup (p q ell D' : Nat) (h : q ^ (D' + 1) ≤ p ^ (D' + 1) * ell ^ D') :
    q ^ (D' + 1) * ell ≤ (p * ell) ^ (D' + 1) := by
  rw [mul_pow']
  show q ^ (D' + 1) * ell ≤ p ^ (D' + 1) * (ell ^ D' * ell)
  have e : p ^ (D' + 1) * (ell ^ D' * ell) = p ^ (D' + 1) * ell ^ D' * ell := by
    generalize p ^ (D' + 1) = A
    generalize ell ^ D' = B
    lib_nat
  rw [e]
  exact Nat.mul_le_mul_right ell h

/-- **Below ℓ in the sub-exponential regime.** -/
theorem bt_poly (L D m ell : Nat) (h1 : L ^ D ≤ m) (h2 : m < ell) : L ^ D < ell := Nat.lt_of_le_of_lt h1 h2

/-- **Monomial count by bit length.** -/
theorem deg_route (ell e b : Nat) (hb : ell + 1 ≤ 2 ^ b) : (ell + 1) ^ e ≤ 2 ^ (b * e) := by
  rw [← pow_mul' 2 b e]
  exact pow_le_base hb e

end LibAccEwBlow

#print axioms LibAccEwBlow.bt_blowup
#print axioms LibAccEwBlow.bt_poly
#print axioms LibAccEwBlow.deg_route
