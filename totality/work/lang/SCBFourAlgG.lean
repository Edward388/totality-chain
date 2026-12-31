/-
  lang/SCBFourAlgG — SC_MAP step S11-B6, Fourier route, all g for products of elliptic curves (conditional). On
  A = E_1 × ⋯ × E_g with generators ordered factor by factor, exp θ (θ = Σ_i (x_i x'_i + y_i y'_i)) has coefficient
  Π_i expT(b_i, c_i) on the monomial e_(b_1) e'_(c_1) ⋯ e_(b_g) e'_(c_g) (checked with exact arithmetic for g ≤ 3 by
  work/data/sc/fourexp_prod.py; the factors are even classes, so the Künneth product has no Koszul signs). Here that
  table is expG g = expT ⊠ ⋯ ⊠ expT (tensT). If a class AlgG of tables on lists contains the empty product and is
  stable under ⊠ with tables of a class Alg1 that satisfies the hypotheses of lang/SCBFourAlg1.exp_alg1 (sums,
  negatives, ι and the five subvariety classes of E × E), then expG g ∈ AlgG for every g (exp_algG).
  This is a conditional reduction: membership of the subvariety classes and stability under external products are
  hypotheses (to be discharged by the cycle class map and Künneth of S4); B6 stays open.
    tensT, unitT, expG, expG_succ, exp_algG
  Lean 4 core plus lang/SCBFourAlg1; no axioms.
-/
import lang.SCBFourAlg1

namespace SCBFourAlgG

open DetChain LibRing SCBExtMul SCBFourExp1 SCBExtDiag1 SCBFourAlg1

section
variable {R : Type} (K : CRing R)

/-- the external product Z ⊠ W on digit lists. -/
def tensT (Z : Nat → Nat → R) (W : List Nat → List Nat → R) : List Nat → List Nat → R
  | [], _ => K.zero
  | _ :: _, [] => K.zero
  | b :: bs, c :: cs => K.mul (Z b c) (W bs cs)

/-- the unit table on the empty lists. -/
def unitT : List Nat → List Nat → R
  | [], [] => K.one
  | [], _ :: _ => K.zero
  | _ :: _, _ => K.zero

/-- exp θ on g factors: expT ⊠ ⋯ ⊠ expT. -/
def expG : Nat → List Nat → List Nat → R
  | 0 => unitT K
  | g + 1 => tensT K (expT K) (expG g)

theorem expG_succ (g : Nat) (b c : Nat) (bs cs : List Nat) :
    expG K (g + 1) (b :: bs) (c :: cs) = K.mul (expT K b c) (expG K g bs cs) := rfl

/-- **exp θ on E^g lies in every ⊠-stable class built from the g = 1 generators (conditional).** -/
theorem exp_algG (Alg1 : (Nat → Nat → R) → Prop) (AlgG : (List Nat → List Nat → R) → Prop)
    (hext : ∀ Z W : Nat → Nat → R, (∀ b c, Z b c = W b c) → Alg1 Z → Alg1 W)
    (hadd : ∀ Z W : Nat → Nat → R, Alg1 Z → Alg1 W → Alg1 (fun b c => K.add (Z b c) (W b c)))
    (hneg : ∀ Z : Nat → Nat → R, Alg1 Z → Alg1 (fun b c => K.neg (Z b c)))
    (hι : ∀ Z : Nat → Nat → R, Alg1 Z → Alg1 (iotT K Z))
    (h1 : Alg1 (fundT K)) (hD : Alg1 (dT K)) (hp1 : Alg1 (pt1T K)) (hp2 : Alg1 (pt2T K)) (hpp : Alg1 (ppT K))
    (hu : AlgG (unitT K)) (hprod : ∀ Z W, Alg1 Z → AlgG W → AlgG (tensT K Z W)) : ∀ g, AlgG (expG K g)
  | 0 => hu
  | g + 1 => hprod (expT K) (expG K g) (exp_alg1 K Alg1 hext hadd hneg hι h1 hD hp1 hp2 hpp)
      (exp_algG Alg1 AlgG hext hadd hneg hι h1 hD hp1 hp2 hpp hu hprod g)

end

end SCBFourAlgG

#print axioms SCBFourAlgG.tensT
#print axioms SCBFourAlgG.unitT
#print axioms SCBFourAlgG.expG
#print axioms SCBFourAlgG.expG_succ
#print axioms SCBFourAlgG.exp_algG
