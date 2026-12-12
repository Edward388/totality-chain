/-
  lang/DivSum11 — T51 / G4 (b1) at all n, tool for (sw1b (iv)): **the local divisor-sum identities** behind
  σ(n) = Σ_g C(n / N g), at a prime power p^e (p = q + 1):
    split p = π π̄ (g = π^a π̄^b, a + b ≤ e):  Σ_{j ≤ e} Σ_{k ≤ j} Cs(k) = Σ_{j ≤ e} p^j,  Cs(0) = 1, Cs(k+1) = p^k (p − 1);
    inert p (g = p^a, 2a ≤ e):              I(e) = Σ_{j ≤ e} p^j,  I(e + 2) = Ci(e + 2) + I(e), Ci(k+1) = p^k (p + 1).
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import lib.Semi

namespace DivSum11

def pw (p : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => pw p k * p

/-- Σ_{i ≤ e} f i. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | e + 1 => sumTo f e + f (e + 1)

/-- the split local conic count (p = q + 1). -/
def Cs (q : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => pw (q + 1) k * q

/-- the inert local conic count. -/
def Ci (q : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => pw (q + 1) k * (q + 2)

/-- Σ_{k ≤ j} Cs(k) = p^j. -/
theorem inner (q : Nat) : ∀ j, sumTo (Cs q) j = pw (q + 1) j
  | 0 => rfl
  | j + 1 => by
    show sumTo (Cs q) j + pw (q + 1) j * q = pw (q + 1) j * (q + 1)
    rw [inner q j]
    lib_nat

/-- **split case.** -/
theorem split (q e : Nat) : sumTo (fun j => sumTo (Cs q) j) e = sumTo (pw (q + 1)) e := by
  induction e with
  | zero => rfl
  | succ e ih =>
    show sumTo (fun j => sumTo (Cs q) j) e + sumTo (Cs q) (e + 1) = sumTo (pw (q + 1)) e + pw (q + 1) (e + 1)
    rw [ih, inner q (e + 1)]

/-- the inert sum, by the two-step recursion. -/
def I (q : Nat) : Nat → Nat
  | 0 => 1
  | 1 => q + 2
  | e + 2 => Ci q (e + 2) + I q e

/-- **inert case.** -/
theorem inert (q : Nat) : ∀ e, I q e = sumTo (pw (q + 1)) e
  | 0 => rfl
  | 1 => by
    show q + 2 = 1 + 1 * (q + 1)
    lib_nat
  | e + 2 => by
    show pw (q + 1) (e + 1) * (q + 2) + I q e = sumTo (pw (q + 1)) e + pw (q + 1) (e + 1) + pw (q + 1) (e + 1) * (q + 1)
    rw [inert q e]
    lib_nat

end DivSum11

#print axioms DivSum11.pw
#print axioms DivSum11.sumTo
#print axioms DivSum11.Cs
#print axioms DivSum11.Ci
#print axioms DivSum11.inner
#print axioms DivSum11.split
#print axioms DivSum11.inert
