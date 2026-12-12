/-
  lang/GalRep — ℓ-adic Galois representations of a number field as compatible systems of finite-level
  representations (third rung of the LGL statement, on top of lang/GalFin).
  Coefficients: O_E = ℤ_ℓ, so a representation G_F → GL_n(ℤ_ℓ) is the compatible family of its reductions
  ρ_k : Gal(L_k/F) → GL_n(ℤ/ℓ^k), each factoring through a finite Galois extension L_k/F.
    Mat, entry, mmI, idI          integer matrices (lists of rows), product, identity
    MatEqMod m A B                A ≡ B (mod m) entrywise, same number of rows
    LevelRep F ℓ n k              L/F finite Galois with group G (GalFin.GalExt) and ρ : G → GL_n(ℤ/ℓ^k):
                                  ρ(σ ∘ τ) ≡ ρ(σ) ρ(τ) and each ρ(σ) invertible mod ℓ^k
    EmbOver j ι ι'                the embedding j : K → L carries ι : F → K to ι' : F → L
    Restricts j σ τ               σ ∈ Aut L restricts to τ ∈ Aut K along j: σ(j β_K) = j(τ β_K)
    GalRepL F ℓ n                 levels k + 1 for every k, embeddings L_(k+1) → L_(k+2) over F, and
                                  ρ_(k+1)(σ) ≡ ρ_k(σ|) (mod ℓ^(k+1)) whenever σ restricts to σ|
    charPoly n A                  det (X I − A) ∈ ℤ[X] (Laplace expansion along the first row)
    HasFrobPoly ρ v P             at every level and every prime 𝔓 of L_k over v, every Frobenius σ at 𝔓
                                  has charPoly ρ_k(σ) ≡ P (mod ℓ^(k+1))
  Lean 4 core only; definitions, no axioms.
-/
import lang.GalFin

namespace GalRep

open NumField GalFin

/-- integer matrices, as lists of rows. -/
abbrev Mat := List (List Int)

/-- the row i of A (empty outside the list). -/
def rowAt : Mat → Nat → List Int
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, i + 1 => rowAt rs i

/-- the entry (i, j) (0 outside the list). -/
def entry (A : Mat) (i j : Nat) : Int := cf (rowAt A i) j

/-- the dot product of two integer lists (extra entries ignored). -/
def dotI : List Int → List Int → Int
  | x :: xs, y :: ys => x * y + dotI xs ys
  | [], _ => 0
  | _ :: _, [] => 0

/-- the column j of A. -/
def colI (A : Mat) (j : Nat) : List Int := A.map (fun r => cf r j)

/-- the product A · B, B with n columns. -/
def mmI (n : Nat) (A B : Mat) : Mat := A.map (fun r => (List.range n).map (fun j => dotI r (colI B j)))

/-- the n × n identity matrix. -/
def idI (n : Nat) : Mat := (List.range n).map (fun i => (List.range n).map (fun j => if i == j then 1 else 0))

/-- A has n rows, each of length n. -/
def SqDims (n : Nat) (A : Mat) : Prop := A.length = n ∧ ∀ row, row ∈ A → row.length = n

/-- A ≡ B (mod m) entrywise, with the same number of rows. -/
def MatEqMod (m : Int) (A B : Mat) : Prop :=
  A.length = B.length ∧ ∀ i j : Nat, Exists fun k : Int => entry A i j - entry B i j = m * k

/-- **a representation of Gal(L/F) on (ℤ/ℓ^k)^n**: rho i is the image of the i-th element of the group list. -/
structure LevelRep (F : NF) (ℓ n k : Nat) where
  L : NF
  ι : Emb F L
  gal : GalExt F L ι
  rho : Nat → Mat
  dims : ∀ i, SqDims n (rho i)
  inv : ∀ i, i < gal.G.length → Exists fun B : Mat => SqDims n B ∧
    MatEqMod (Int.ofNat (ℓ ^ k)) (mmI n (rho i) B) (idI n) ∧ MatEqMod (Int.ofNat (ℓ ^ k)) (mmI n B (rho i)) (idI n)
  hom : ∀ a b c : Nat, ∀ ha : a < gal.G.length, ∀ hb : b < gal.G.length, ∀ hc : c < gal.G.length,
    IsComp (gal.G.get ⟨a, ha⟩) (gal.G.get ⟨b, hb⟩) (gal.G.get ⟨c, hc⟩) →
      MatEqMod (Int.ofNat (ℓ ^ k)) (rho c) (mmI n (rho a) (rho b))

/-- the embedding j : K → L carries ι : F → K to ι' : F → L:
  j(e(β_K)/d) = e'(β_L)/d', i.e. d' · hcomp e j.e j.d ≡ d · j.d^m · e' (mod h_L), m = deg e. -/
def EmbOver {F K L : NF} (j : Emb K L) (ι : Emb F K) (ι' : Emb F L) : Prop :=
  EqIn L.f (scZ (Int.ofNat ι'.d) (hcomp ι.e j.e (Int.ofNat j.d)))
    (scZ (Int.ofNat ι.d * (Int.ofNat j.d) ^ (ι.e.length - 1)) ι'.e)

/-- σ ∈ Aut L restricts to τ ∈ Aut K along j: σ(j β_K) = j(τ β_K), i.e.
  hcomp j.e σ.s σ.d / (σ.d^m j.d) = hcomp τ.s j.e j.d / (j.d^m' τ.d), cross-multiplied. -/
def Restricts {K L : NF} (j : Emb K L) (σ : Aut L) (τ : Aut K) : Prop :=
  EqIn L.f (scZ ((Int.ofNat j.d) ^ (τ.s.length - 1) * Int.ofNat τ.d) (hcomp j.e σ.s (Int.ofNat σ.d)))
    (scZ ((Int.ofNat σ.d) ^ (j.e.length - 1) * Int.ofNat j.d) (hcomp τ.s j.e (Int.ofNat j.d)))

/-- **a continuous representation G_F → GL_n(ℤ_ℓ)**, as the compatible family of its reductions mod ℓ^(k+1). -/
structure GalRepL (F : NF) (ℓ n : Nat) where
  lev : (k : Nat) → LevelRep F ℓ n (k + 1)
  j : (k : Nat) → Emb (lev k).L (lev (k + 1)).L
  over : ∀ k, EmbOver (j k) (lev k).ι (lev (k + 1)).ι
  compat : ∀ k a b : Nat, ∀ ha : a < (lev (k + 1)).gal.G.length, ∀ hb : b < (lev k).gal.G.length,
    Restricts (j k) ((lev (k + 1)).gal.G.get ⟨a, ha⟩) ((lev k).gal.G.get ⟨b, hb⟩) →
      MatEqMod (Int.ofNat (ℓ ^ (k + 1))) ((lev (k + 1)).rho a) ((lev k).rho b)

/-- polynomial matrices (entries in ℤ[X], lowest degree first). -/
abbrev PMat := List (List ZP)

/-- delete the entry j of a list. -/
def dropAt {α : Type} : List α → Nat → List α
  | [], _ => []
  | _ :: xs, 0 => xs
  | x :: xs, j + 1 => x :: dropAt xs j

/-- the sign-alternating sum Σ_j (−1)^j r_j · minor_j, minor j given as a function. -/
def lapSum (minor : Nat → ZP) : List ZP → Nat → ZP
  | [], _ => []
  | c :: r, j =>
    addZ (scZ (if j % 2 == 0 then 1 else -1) (mulZ c (minor j))) (lapSum minor r (j + 1))

/-- the determinant of a square polynomial matrix, Laplace expansion along the first row (fuel: the size). -/
def detP : Nat → PMat → ZP
  | 0, _ => [1]
  | _ + 1, [] => [1]
  | m + 1, r :: rs => lapSum (fun j => detP m (rs.map (fun row => dropAt row j))) r 0

/-- X I − A as a polynomial matrix. -/
def xMinus (n : Nat) (A : Mat) : PMat :=
  (List.range n).map (fun i => (List.range n).map (fun j =>
    if i == j then [-(entry A i j), 1] else [-(entry A i j)]))

/-- the characteristic polynomial det (X I − A). -/
def charPoly (n : Nat) (A : Mat) : ZP := detP n (xMinus n A)

/-- **ρ has Frobenius polynomial P at the place v**: at every level k + 1, for every prime 𝔓 of L over v and
  every Frobenius element σ at 𝔓 in the group list, charPoly ρ(σ) ≡ P (mod ℓ^(k+1)). -/
def HasFrobPoly {F : NF} {ℓ n : Nat} (ρ : GalRepL F ℓ n) (v : Place F) (P : ZP) : Prop :=
  ∀ k : Nat, ∀ Pa : PrimeAbove F (ρ.lev k).L (ρ.lev k).ι v, ∀ a : Nat, ∀ ha : a < (ρ.lev k).gal.G.length,
    Frob Pa ((ρ.lev k).gal.G.get ⟨a, ha⟩) →
      PEqMod (Int.ofNat (ℓ ^ (k + 1))) (charPoly n ((ρ.lev k).rho a)) P

end GalRep

#print axioms GalRep.rowAt
#print axioms GalRep.entry
#print axioms GalRep.dotI
#print axioms GalRep.colI
#print axioms GalRep.mmI
#print axioms GalRep.idI
#print axioms GalRep.SqDims
#print axioms GalRep.MatEqMod
#print axioms GalRep.LevelRep
#print axioms GalRep.EmbOver
#print axioms GalRep.Restricts
#print axioms GalRep.GalRepL
#print axioms GalRep.dropAt
#print axioms GalRep.lapSum
#print axioms GalRep.detP
#print axioms GalRep.xMinus
#print axioms GalRep.charPoly
#print axioms GalRep.HasFrobPoly
