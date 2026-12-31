/-
  lib/Cubic83.lean — T46 shared library (G2318, for agent1 T49): three more class-number-three discriminants.
    d     F₀              F₁               cubic (discriminant −d)
    −83   x²+xy+21y²      3x²+xy+7y²       x³ − 2x² − 2x − 1
    −107  x²+xy+27y²      3x²+xy+9y²       x³ − x² − 3x − 2
    −139  x²+xy+35y²      5x²+xy+7y²       x³ − 2x² + 2x − 3
  artin83, artin107, artin139   #roots of the cubic mod p = 1 + (r₀(p) − r₁(p))/2 for primes p < 200, p ≠ d
  disj83, disj107, disj139      primes p > 9 are not represented by both F₀ and F₁ (lib/DisjGen.disjGen)
  Lean 4 core only, no axioms (tables decided).
-/
import lib.Cubic23
import lib.DisjGen

namespace LibCubic83
open LibQuat11Points LibCubic23 LibGcd LibNormPiA LibDisjPQ LibDisjGen

def nroots3 (a b c : Int) (p : Nat) : Int :=
  (((rangeN p).filter (fun (x : Nat) => decide ((((x : Int) * x * x + a * x * x + b * x + c) % (p : Int)) = 0))).length : Nat)

def okK (a b c q0 P Q : Int) (p : Nat) : Bool := decide (2 * (nroots3 a b c p - 1) = rq 1 1 q0 p - rq P 1 Q p)

def primesNot (d : Nat) : List Nat := 2 :: (LibCMRecip.oddPrimes200.filter (fun p => !(decide (p = d))))

theorem artin83 : (primesNot 83).all (okK (-2) (-2) (-1) 21 3 7) = true := by decide +kernel
theorem artin107 : (primesNot 107).all (okK (-1) (-3) (-2) 27 3 9) = true := by decide +kernel
theorem artin139 : (primesNot 139).all (okK (-2) 2 (-3) 35 5 7) = true := by decide +kernel

/-- p > m > 0 ⇒ p ∤ m (as integers). -/
theorem ndvG {p m : Nat} (hp : m < p) (hm0 : 0 < m) : ¬ IDv (p : Int) (m : Int) := fun h => by
  have h' : p ∣ m := idv_natAbs h
  obtain ⟨k, hk⟩ := h'
  cases k with
  | zero => rw [hk] at hm0; exact Nat.lt_irrefl 0 hm0
  | succ k =>
    have : p ≤ m := by rw [hk]; exact Nat.le_add_left p (p * k)
    exact Nat.lt_irrefl p (Nat.lt_of_le_of_lt this hp)

theorem p0' {p : Nat} (hp : 9 < p) : (p : Int) ≠ 0 := natCast_ne (Nat.lt_trans (by decide) hp)

theorem disj83 {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp : 9 < p) {u v w z : Int}
    (h0 : F0 ((1 + 2 : Nat) : Int) ((5 + 2 : Nat) : Int) u v = (p : Int))
    (h1 : F1 ((1 + 2 : Nat) : Int) ((5 + 2 : Nat) : Int) w z = (p : Int)) : False :=
  disjGen 1 5 hP (p0' hp) (ndvG (Nat.lt_trans (by decide) hp) (by decide))
    (ndvG (Nat.lt_trans (by decide) hp) (by decide)) h0 h1

theorem disj107 {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp : 9 < p) {u v w z : Int}
    (h0 : F0 ((1 + 2 : Nat) : Int) ((7 + 2 : Nat) : Int) u v = (p : Int))
    (h1 : F1 ((1 + 2 : Nat) : Int) ((7 + 2 : Nat) : Int) w z = (p : Int)) : False :=
  disjGen 1 7 hP (p0' hp) (ndvG (Nat.lt_trans (by decide) hp) (by decide)) (ndvG hp (by decide)) h0 h1

theorem disj139 {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp : 9 < p) {u v w z : Int}
    (h0 : F0 ((3 + 2 : Nat) : Int) ((5 + 2 : Nat) : Int) u v = (p : Int))
    (h1 : F1 ((3 + 2 : Nat) : Int) ((5 + 2 : Nat) : Int) w z = (p : Int)) : False :=
  disjGen 3 5 hP (p0' hp) (ndvG (Nat.lt_trans (by decide) hp) (by decide))
    (ndvG (Nat.lt_trans (by decide) hp) (by decide)) h0 h1

end LibCubic83

#print axioms LibCubic83.artin83
#print axioms LibCubic83.artin107
#print axioms LibCubic83.artin139
#print axioms LibCubic83.disj83
#print axioms LibCubic83.disj107
#print axioms LibCubic83.disj139

#print axioms LibCubic83.ndvG
#print axioms LibCubic83.p0'
