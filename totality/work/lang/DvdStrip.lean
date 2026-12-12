/-
  lang/DvdStrip — stripping coprime factors (TowerExists step T4, primitive element: the gcd is linear). In any
  commutative ring, if D is coprime (a Bezout relation a D + b l = 1) to every factor l of a list ls and D divides
  x0 · Π ls, then D divides x0 (lang/LinCoprime.euclid applied once per factor). In T4: D = φ(gcd), ls = the
  factors x − β_j (j ≠ 1) of the minimal polynomial of β, coprime to D by LinCoprime.lin_coprime because
  f(γ − cβ_j) ≠ 0; so φ(gcd) divides x − β.
    lprod, AllCop, strip
  Lean 4 core plus lang/LinCoprime; proofs by hand (lib_ring), no axioms.
-/
import lang.LinCoprime

namespace DvdStrip

open DetChain

variable {S : Type} (P : CRing S)

/-- the product of a list. -/
def lprod : List S → S
  | [] => P.one
  | a :: l => P.mul a (lprod l)

/-- D is coprime to every element of the list. -/
def AllCop (D : S) : List S → Prop
  | [] => True
  | l :: ls => (Exists fun a => Exists fun b => P.add (P.mul a D) (P.mul b l) = P.one) ∧ AllCop D ls

/-- **stripping coprime factors**: D | x0 · Π ls and D coprime to every l ∈ ls ⇒ D | x0. -/
theorem strip (D x0 : S) : ∀ ls : List S, AllCop P D ls →
    (Exists fun t => P.mul x0 (lprod P ls) = P.mul D t) → Exists fun t => x0 = P.mul D t
  | [], _, ⟨t, h⟩ => ⟨t, by
      have h' : P.mul x0 P.one = P.mul D t := h
      calc x0 = P.mul x0 P.one := by lib_ring
        _ = _ := h'⟩
  | l :: ls, ⟨⟨a, b, hB⟩, hc⟩, ⟨t, h⟩ => by
    have h' : P.mul l (P.mul x0 (lprod P ls)) = P.mul D t := by
      have e : P.mul x0 (P.mul l (lprod P ls)) = P.mul D t := h
      calc P.mul l (P.mul x0 (lprod P ls)) = P.mul x0 (P.mul l (lprod P ls)) := by lib_ring
        _ = _ := e
    exact strip D x0 ls hc ⟨_, LinCoprime.euclid P a b D l (P.mul x0 (lprod P ls)) t hB h'⟩

end DvdStrip

#print axioms DvdStrip.strip
