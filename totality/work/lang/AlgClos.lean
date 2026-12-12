/-
  lang/AlgClos — an algebraic closure of ℚ_ℓ as a tower of finite Galois extensions with fixed embeddings
  (item P2d-1 of the LGL model table; the tilt and θ of B_dR only need O_(Q̄_ℓ)/ℓ^k, so no completion is used).
  Level m is K_m = ℚ_ℓ[y]/(h_m), h_m irreducible over ℚ_ℓ (GalRepW.CoefIrr); its integers are handled through
  ℤ[y]/(h_m, ℓ^N). The embedding K_m → K_(m+1) sends y to an ℓ-adic root of h_m in K_(m+1), given as a compatible
  sequence j m N (mod ℓ^N). The embeddings are part of the data: identifying elements through arbitrary embeddings
  would make conjugates (i and −i) equal. Every K_m is Galois (h_m has deg h_m distinct roots in K_m), and the
  union is algebraically closed (every h irreducible over ℚ_ℓ has a root in some K_m). Such towers exist (finitely
  many extensions of each degree, Krasner; K_m = compositum of those of degree ≤ m), and any two are isomorphic,
  so statements quantified over "some tower" and "every tower" agree for isomorphism-invariant properties.
    RootSeq ℓ h H r          r N (mod (H, ℓ^N)) is a compatible sequence of roots of h in ℤ_ℓ[y]/(H)
    DistinctSeq ℓ H r r'     two such sequences differ modulo some ℓ^N
    Tower ℓ                  the tower: h, embeddings j, Galois, closed
    pushStep, pushTo         carrying an element of level m to level m + d (mod ℓ^k)
    EltK T k                 an element of O_(Q̄_ℓ)/ℓ^k: a level and a polynomial
    EqK T k x y              equal after carrying both to a common level
    addK, mulK, powK         ring operations (at the level x.lev + y.lev)
  Lean 4 core plus lang/GalRepW; definitions, no axioms.
-/
import lang.GalRepW

namespace AlgClos

open NumField GalFin GalRepW

/-- r is a compatible sequence of roots of h in ℤ_ℓ[y]/(H): h(r N) ≡ 0 and r (N+1) ≡ r N modulo (H, ℓ^N). -/
def RootSeq (ℓ : Nat) (h H : ZP) (r : Nat → ZP) : Prop :=
  ∀ N : Nat, EqW H (Int.ofNat (ℓ ^ N)) (hcomp h (r N) 1) [] ∧ EqW H (Int.ofNat (ℓ ^ N)) (r (N + 1)) (r N)

/-- two root sequences are different: they differ modulo some ℓ^N. -/
def DistinctSeq (ℓ : Nat) (H : ZP) (r r' : Nat → ZP) : Prop :=
  Exists fun N : Nat => EqW H (Int.ofNat (ℓ ^ N)) (r N) (r' N) → False

/-- **an algebraic closure of ℚ_ℓ**: Galois levels K_m with fixed embeddings, closed under adjoining roots. -/
structure Tower (ℓ : Nat) where
  h : Nat → ZP
  irr : ∀ m, CoefIrr ℓ (h m)
  j : Nat → Nat → ZP
  emb : ∀ m, RootSeq ℓ (h m) (h (m + 1)) (j m)
  galois : ∀ m, Exists fun rs : List (Nat → ZP) => rs.length = degZ (h m) ∧
    (∀ r, r ∈ rs → RootSeq ℓ (h m) (h m) r) ∧
    ∀ a b : Nat, ∀ ha : a < rs.length, ∀ hb : b < rs.length, a ≠ b →
      DistinctSeq ℓ (h m) (rs.get ⟨a, ha⟩) (rs.get ⟨b, hb⟩)
  closed : ∀ g : ZP, CoefIrr ℓ g → Exists fun m : Nat => Exists fun r : Nat → ZP => RootSeq ℓ g (h m) r

/-- one step K_m → K_(m+1) modulo ℓ^k: a(y) ↦ a(j m k). -/
def pushStep {ℓ : Nat} (T : Tower ℓ) (k m : Nat) (a : ZP) : ZP := hcomp a (T.j m k) 1

/-- carry an element of level m to level m + d (modulo ℓ^k). -/
def pushTo {ℓ : Nat} (T : Tower ℓ) (k m : Nat) : Nat → ZP → ZP
  | 0, a => a
  | d + 1, a => pushStep T k (m + d) (pushTo T k m d a)

/-- an element of O_(Q̄_ℓ)/ℓ^k: a level and a representative in ℤ[y]/(h_level). -/
structure EltK {ℓ : Nat} (T : Tower ℓ) (k : Nat) where
  lev : Nat
  a : ZP

/-- equality in O_(Q̄_ℓ)/ℓ^k: carried to a common level M (≥ both), the representatives agree mod (h_M, ℓ^k). -/
def EqK {ℓ : Nat} (T : Tower ℓ) (k : Nat) (x y : EltK T k) : Prop :=
  Exists fun d : Nat => Exists fun e : Nat => x.lev + d = y.lev + e ∧
    EqW (T.h (x.lev + d)) (Int.ofNat (ℓ ^ k)) (pushTo T k x.lev d x.a) (pushTo T k y.lev e y.a)

/-- the sum: both carried to level x.lev + y.lev (= y.lev + x.lev). -/
def addK {ℓ : Nat} (T : Tower ℓ) (k : Nat) (x y : EltK T k) : EltK T k :=
  ⟨x.lev + y.lev, addZ (pushTo T k x.lev y.lev x.a) (pushTo T k y.lev x.lev y.a)⟩

/-- the product, likewise. -/
def mulK {ℓ : Nat} (T : Tower ℓ) (k : Nat) (x y : EltK T k) : EltK T k :=
  ⟨x.lev + y.lev, mulZ (pushTo T k x.lev y.lev x.a) (pushTo T k y.lev x.lev y.a)⟩

/-- x^n. -/
def powK {ℓ : Nat} (T : Tower ℓ) (k : Nat) (x : EltK T k) (n : Nat) : EltK T k := ⟨x.lev, powZ x.a n⟩

end AlgClos

#print axioms AlgClos.RootSeq
#print axioms AlgClos.DistinctSeq
#print axioms AlgClos.Tower
#print axioms AlgClos.pushStep
#print axioms AlgClos.pushTo
#print axioms AlgClos.EltK
#print axioms AlgClos.EqK
#print axioms AlgClos.addK
#print axioms AlgClos.mulK
#print axioms AlgClos.powK
