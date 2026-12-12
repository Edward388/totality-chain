/-
  bsd/Res97.lean — T39 (goal G289e-4): residue tables for the second descent on the coverings of E_42486, by rfl.
    sq97          −1, 2, 3, 73 are squares mod 97 (explicit roots),
    tab5_g2root   at every (x, z) mod 97, not both 0, with G2(x, z) ≡ 0: −6·G1(x, z) is not a square mod 97,
    tab5_g1root   at every (x, z) mod 97, not both 0, with G1(x, z) ≡ 0: G2(x, z) is not a square mod 97,
    sq73          −1, 2, 3, 97 are squares mod 73,
    tab7_h2root, tab7_h1root   the same for C7 (H1, H2, c = 438 = 6·73) mod 73,
    zero_sq97, zero_sq73   s² ≡ 0 ⇒ s ≡ 0.
  Residues are natural numbers below p; negative coefficients are taken mod p.
  G1 = 3X² − 16XZ − 3Z², G2 = 4X² + 3XZ − 4Z², H1 = 2X² + 9XZ − 2Z², H2 = 9X² − 8XZ − 9Z².
  Lean 4 core, rfl.
-/

set_option maxRecDepth 100000

namespace Res97

/-- is x a square mod p (x < p) -/
def isSq (p x : Nat) : Bool := (List.range p).any (fun s => Nat.beq (s * s % p) x)

/-- all pairs (x, z) mod p, not both 0 -/
def pairs (p : Nat) : List (Nat × Nat) :=
  (List.range p).flatMap (fun x => (List.range p).filterMap (fun z => if x + z == 0 then none else some (x, z)))

-- C5 mod 97: G2 ≡ 4x² + 3xz + 93z², G1 ≡ 3x² + 81xz + 94z², −6·G1 ≡ 79x² + 96xz + 18z²
def g2_97 (x z : Nat) : Nat := (4 * x * x + 3 * x * z + 93 * z * z) % 97
def g1_97 (x z : Nat) : Nat := (3 * x * x + 81 * x * z + 94 * z * z) % 97
def m6g1_97 (x z : Nat) : Nat := (79 * x * x + 96 * x * z + 18 * z * z) % 97

theorem sq97 : isSq 97 96 = true ∧ isSq 97 2 = true ∧ isSq 97 3 = true ∧ isSq 97 73 = true := ⟨rfl, rfl, rfl, rfl⟩

def tab5_g2root : Bool := (pairs 97).all (fun pr => !(Nat.beq (g2_97 pr.1 pr.2) 0) || !(isSq 97 (m6g1_97 pr.1 pr.2)))
def tab5_g1root : Bool := (pairs 97).all (fun pr => !(Nat.beq (g1_97 pr.1 pr.2) 0) || !(isSq 97 (g2_97 pr.1 pr.2)))

theorem tab5_g2root_ok : tab5_g2root = true := rfl
theorem tab5_g1root_ok : tab5_g1root = true := rfl

-- C7 mod 73: H2 ≡ 9x² + 65xz + 64z², H1 ≡ 2x² + 9xz + 71z², c·H1 = 438·H1 ≡ 0, so the unit part is 6·H1
def h2_73 (x z : Nat) : Nat := (9 * x * x + 65 * x * z + 64 * z * z) % 73
def h1_73 (x z : Nat) : Nat := (2 * x * x + 9 * x * z + 71 * z * z) % 73
def s6h1_73 (x z : Nat) : Nat := (12 * x * x + 54 * x * z + 61 * z * z) % 73

theorem sq73 : isSq 73 72 = true ∧ isSq 73 2 = true ∧ isSq 73 3 = true ∧ isSq 73 24 = true := ⟨rfl, rfl, rfl, rfl⟩

def tab7_h2root : Bool := (pairs 73).all (fun pr => !(Nat.beq (h2_73 pr.1 pr.2) 0) || !(isSq 73 (s6h1_73 pr.1 pr.2)))
def tab7_h1root : Bool := (pairs 73).all (fun pr => !(Nat.beq (h1_73 pr.1 pr.2) 0) || !(isSq 73 (h2_73 pr.1 pr.2)))

theorem tab7_h2root_ok : tab7_h2root = true := rfl
theorem tab7_h1root_ok : tab7_h1root = true := rfl

def zsq (p : Nat) : Bool := (List.range p).all (fun s => !(Nat.beq (s * s % p) 0) || Nat.beq s 0)
theorem zero_sq97 : zsq 97 = true := rfl
theorem zero_sq73 : zsq 73 = true := rfl

end Res97

#print axioms Res97.sq97
#print axioms Res97.tab5_g2root_ok
#print axioms Res97.tab5_g1root_ok
#print axioms Res97.sq73
#print axioms Res97.tab7_h2root_ok
#print axioms Res97.tab7_h1root_ok
#print axioms Res97.zero_sq97
#print axioms Res97.zero_sq73
