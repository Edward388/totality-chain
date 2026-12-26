/-
  lang/CountDiv — LGL Shimura step, piece E9 (divisibility of point counts): for Weil numbers α, β with a = α + β and
  q = α β, the Lefschetz count N_n = 1 + q^n − α^n − β^n factors as (1 − α^n)(1 − β^n) (count_factor), and with the
  geometric sums g_n(x) = 1 + x + ⋯ + x^(n−1) (gS, geo: 1 − x^n = (1 − x) g_n(x)) one gets N_n = N_1 · g_n(α) g_n(β).
  The cofactor is a polynomial in a and q: G_(n+1) = 1 + t_n + q G_n with t_n = s_1 + ⋯ + s_n (tS, GS, GS_eq), so
  N_1 divides N_n in the coefficient ring of a and q (count_div; for a Frobenius matrix M, N_n = N_1 · G_n(tr M, det M),
  count_div_N): #E(F_q) divides #E(F_(q^n)).
    pow_mulR, gS, geo, gS_shift, tS, GS, xg, GS_eq, count_factor, count_div, count_div_N
  Lean 4 core plus lang/FrobWeil; proofs by hand (lib_ring), no axioms.
-/
import lang.FrobWeil

namespace CountDiv

open DetChain LibRing FrobTrace2 FrobWeil

section
variable {R : Type} (K : CRing R)

theorem pow_mulR (α β : R) : ∀ n, powR K (K.mul α β) n = K.mul (powR K α n) (powR K β n)
  | 0 => by
    show K.one = K.mul K.one K.one
    lib_ring
  | n + 1 => by
    show K.mul (K.mul α β) (powR K (K.mul α β) n) = K.mul (K.mul α (powR K α n)) (K.mul β (powR K β n))
    rw [pow_mulR α β n]
    lib_ring

/-- g_n(x) = 1 + x + ⋯ + x^(n−1). -/
def gS (x : R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (gS x n) (powR K x n)

/-- **1 − x^n = (1 − x) g_n(x).** -/
theorem geo (x : R) : ∀ n, K.add K.one (K.neg (powR K x n)) = K.mul (K.add K.one (K.neg x)) (gS K x n)
  | 0 => by
    show K.add K.one (K.neg K.one) = K.mul (K.add K.one (K.neg x)) K.zero
    lib_ring
  | n + 1 => by
    show K.add K.one (K.neg (K.mul x (powR K x n)))
      = K.mul (K.add K.one (K.neg x)) (K.add (gS K x n) (powR K x n))
    rw [show K.mul (K.add K.one (K.neg x)) (K.add (gS K x n) (powR K x n))
        = K.add (K.mul (K.add K.one (K.neg x)) (gS K x n)) (K.mul (K.add K.one (K.neg x)) (powR K x n)) from by lib_ring,
      ← geo x n]
    lib_ring

theorem gS_shift (x : R) : ∀ n, gS K x (n + 1) = K.add K.one (K.mul x (gS K x n))
  | 0 => by
    show K.add K.zero K.one = K.add K.one (K.mul x K.zero)
    lib_ring
  | n + 1 => by
    show K.add (gS K x (n + 1)) (K.mul x (powR K x n)) = K.add K.one (K.mul x (K.add (gS K x n) (powR K x n)))
    rw [gS_shift x n]
    lib_ring

/-- t_n = s_1 + ⋯ + s_n. -/
def tS (a q : R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (tS a q n) (sN K a q (n + 1))

/-- G_0 = 0, G_(n+1) = 1 + t_n + q G_n. -/
def GS (a q : R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (K.add K.one (tS K a q n)) (K.mul q (GS a q n))

theorem xg (α β : R) : ∀ n, K.add (K.mul α (gS K α n)) (K.mul β (gS K β n)) = tS K (K.add α β) (K.mul α β) n
  | 0 => by
    show K.add (K.mul α K.zero) (K.mul β K.zero) = K.zero
    lib_ring
  | n + 1 => by
    show K.add (K.mul α (K.add (gS K α n) (powR K α n))) (K.mul β (K.add (gS K β n) (powR K β n)))
      = K.add (tS K (K.add α β) (K.mul α β) n) (sN K (K.add α β) (K.mul α β) (n + 1))
    rw [← xg α β n, s_weil K α β (n + 1)]
    show K.add (K.mul α (K.add (gS K α n) (powR K α n))) (K.mul β (K.add (gS K β n) (powR K β n)))
      = K.add (K.add (K.mul α (gS K α n)) (K.mul β (gS K β n))) (K.add (K.mul α (powR K α n)) (K.mul β (powR K β n)))
    lib_ring

/-- **G_n(α + β, α β) = g_n(α) g_n(β).** -/
theorem GS_eq (α β : R) : ∀ n, GS K (K.add α β) (K.mul α β) n = K.mul (gS K α n) (gS K β n)
  | 0 => by
    show K.zero = K.mul K.zero K.zero
    lib_ring
  | n + 1 => by
    rw [gS_shift K α n, gS_shift K β n]
    show K.add (K.add K.one (tS K (K.add α β) (K.mul α β) n)) (K.mul (K.mul α β) (GS K (K.add α β) (K.mul α β) n))
      = K.mul (K.add K.one (K.mul α (gS K α n))) (K.add K.one (K.mul β (gS K β n)))
    rw [GS_eq α β n, ← xg K α β n]
    lib_ring

/-- **N_n = (1 − α^n)(1 − β^n).** -/
theorem count_factor (α β : R) (n : Nat) :
    K.add (K.add K.one (powR K (K.mul α β) n)) (K.neg (K.add (powR K α n) (powR K β n)))
      = K.mul (K.add K.one (K.neg (powR K α n))) (K.add K.one (K.neg (powR K β n))) := by
  rw [pow_mulR K α β n]
  lib_ring

/-- **N_n = (1 − α)(1 − β) · G_n(α + β, α β).** -/
theorem count_div (α β : R) (n : Nat) :
    K.add (K.add K.one (powR K (K.mul α β) n)) (K.neg (K.add (powR K α n) (powR K β n)))
      = K.mul (K.mul (K.add K.one (K.neg α)) (K.add K.one (K.neg β))) (GS K (K.add α β) (K.mul α β) n) := by
  rw [count_factor K α β n, geo K α n, geo K β n, GS_eq K α β n]
  lib_ring

/-- **for a Frobenius matrix M: N_n = N_1 · G_n(tr M, det M).** -/
theorem count_div_N (M : M2 R) (α β : R) (ha : tr K M = K.add α β) (hq : det K M = K.mul α β) (N : Nat → R)
    (hN : ∀ n, N n = K.add (K.add K.one (powR K (K.mul α β) n)) (K.neg (tr K (pow2 K M n)))) (n : Nat) :
    N n = K.mul (N 1) (GS K (tr K M) (det K M) n) := by
  rw [count_weil K M α β ha hq N hN n, count_weil K M α β ha hq N hN 1, ha, hq, count_div K α β n]
  show _ = K.mul (K.add (K.add K.one (K.mul (K.mul α β) K.one)) (K.neg (K.add (K.mul α K.one) (K.mul β K.one))))
    (GS K (K.add α β) (K.mul α β) n)
  lib_ring

end

end CountDiv

#print axioms CountDiv.pow_mulR
#print axioms CountDiv.gS
#print axioms CountDiv.geo
#print axioms CountDiv.gS_shift
#print axioms CountDiv.tS
#print axioms CountDiv.GS
#print axioms CountDiv.xg
#print axioms CountDiv.GS_eq
#print axioms CountDiv.count_factor
#print axioms CountDiv.count_div
#print axioms CountDiv.count_div_N
