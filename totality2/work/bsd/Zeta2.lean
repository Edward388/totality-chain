/-
  bsd/Zeta2.lean — T39 cycle 2: points over F_{p²} and the Frobenius polynomial.

  Lean 4 core plus BSDChain (cntG, hasseOK). Concrete counts by `rfl`.

  For good p the zeta function of E/F_p is (1 − aT + pT²)/((1 − T)(1 − pT)) with a = p + 1 − N₁,
  so N₂ = #E(F_{p²}) = p² + 1 − (a² − 2p) = (p + 1)² − a². At a multiplicative prime the
  numerator is 1 − aT (a = ±1) and N₂ = p² + 1 − a². These identities are where "placing points"
  (counting N₁, N₂) and "reading the L-factor" (the polynomial 1 − aT + pT²) meet; Hasse's bound
  |a| ≤ 2√p is the statement that this polynomial has complex roots of absolute value √p.

  F_{p²} = F_p[t]/(t² − c t − d) with (c, d) an irreducible choice per p; an element is u + v t.

  Proved here (rfl):
    zeta2_11a     11a, p = 2, 3, 5, 7, 13 (good): N₂ + a² = (p + 1)²;  p = 11 (bad): N₂ + a² = p² + 1
    zeta2_37a     37a, p = 2, 3, 5, 7, 11, 13 (good): N₂ + a² = (p + 1)²
-/
import BSDChain

namespace Zeta2
open BSDChain

structure F2 where
  u : Nat
  v : Nat

def F2.add (p : Nat) (x y : F2) : F2 := ⟨(x.u + y.u) % p, (x.v + y.v) % p⟩
def F2.mul (p c d : Nat) (x y : F2) : F2 :=
  ⟨(x.u * y.u + x.v * y.v * d) % p, (x.u * y.v + x.v * y.u + x.v * y.v * c) % p⟩
def F2.beq (x y : F2) : Bool := Nat.beq x.u y.u && Nat.beq x.v y.v

def elems (p : Nat) : List F2 :=
  (List.range p).flatMap (fun u => (List.range p).map (fun v => ⟨u, v⟩))

/-- Irreducible t² − c t − d over F_p, for the primes used. -/
def irr : Nat → Nat × Nat
  | 2 => (1, 1)
  | 3 => (0, 2)
  | 5 => (0, 2)
  | 7 => (0, 6)
  | 11 => (0, 10)
  | 13 => (0, 2)
  | _ => (0, 0)

/-- #E(F_{p²}) for y² + y + Q(x) = P(x), the point at infinity included. -/
def cnt2 (lhs rhs : (F2 → F2 → F2) → (F2 → F2 → F2) → F2 → F2 → F2) (p : Nat) : Nat :=
  let c := (irr p).1
  let d := (irr p).2
  let m := F2.mul p c d
  let a := F2.add p
  let E := elems p
  (E.flatMap (fun x => E.filter (fun y => F2.beq (lhs m a x y) (rhs m a x y)))).length + 1

/-- 11a: y² + y + x² = x³. -/
def L11 (m a : F2 → F2 → F2) (x y : F2) : F2 := a (a (m y y) y) (m x x)
def R11 (m _ : F2 → F2 → F2) (x _ : F2) : F2 := m (m x x) x
/-- 37a: y² + y + x = x³. -/
def L37 (m a : F2 → F2 → F2) (x y : F2) : F2 := a (a (m y y) y) x
def R37 (m _ : F2 → F2 → F2) (x _ : F2) : F2 := m (m x x) x

/-- a² from N₁ in ℕ: (p+1−N₁)² + (N₁−(p+1))². -/
def asq (p n1 : Nat) : Nat := (p + 1 - n1) * (p + 1 - n1) + (n1 - (p + 1)) * (n1 - (p + 1))

def goodOK (L R : Nat → Nat → Nat) (L2 R2 : (F2 → F2 → F2) → (F2 → F2 → F2) → F2 → F2 → F2)
    (p : Nat) : Bool :=
  Nat.beq (cnt2 L2 R2 p + asq p (cntG L R p + 1)) ((p + 1) * (p + 1))

def badOK (L R : Nat → Nat → Nat) (L2 R2 : (F2 → F2 → F2) → (F2 → F2 → F2) → F2 → F2 → F2)
    (p : Nat) : Bool :=
  Nat.beq (cnt2 L2 R2 p + asq p (cntG L R p + 1)) (p * p + 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem zeta2_11a : [2, 3, 5, 7, 13].all (goodOK BSDChain.L11 BSDChain.R11 L11 R11) = true ∧
    badOK BSDChain.L11 BSDChain.R11 L11 R11 11 = true := ⟨rfl, rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem zeta2_37a : [2, 3, 5, 7, 11, 13].all (goodOK BSDChain.L37 BSDChain.R37 L37 R37) = true := rfl

end Zeta2

#print axioms Zeta2.zeta2_11a
#print axioms Zeta2.zeta2_37a
