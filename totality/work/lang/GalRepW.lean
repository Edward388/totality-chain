/-
  lang/GalRepW — ℓ-adic Galois representations with coefficients in W = ℤ_ℓ[y]/(h), h monic and irreducible over
  ℚ_ℓ (an order of a finite extension E of ℚ_ℓ, ramified or not; O_E itself for a suitable h). Item P2a of the LGL
  model table: the standard statement uses coefficients in any finite extension of ℚ_ℓ (the completion of the
  Hecke field at a prime over ℓ may be ramified, and a representation with traces in ℚ_ℓ may need a larger field
  by the local Brauer obstruction); an earlier draft allowed only unramified E (h irreducible mod ℓ).
  Item P2b: absolute irreducibility (Burnside: the images span M_n(E)).
    EqW h m a b              a ≡ b in ℤ[y]/(h, m)
    MatW, entW, mmW, idW     matrices over ℤ[y], entries, product, identity
    MatEqW h m A B           entrywise ≡ in ℤ[y]/(h, m)
    LevelRepW, GalRepW       as GalRep.LevelRep / GalRepL with W-coefficients
    XP, addX, mulX, detX     polynomials in X over ℤ[y]; Laplace determinant
    charPolyW n A            det (X I − A) over ℤ[y]
    HasFrobPolyW, UnramW, GalMatchW   as GalRep.HasFrobPoly, LGLGal.Unram, LGLGal.GalMatch
    CoefIrr ℓ h              h monic of degree ≥ 1 and irreducible over ℚ_ℓ (no monic factorisation mod ℓ^(N+1))
    AbsIrrW ρ                at some level k, n² images whose n² × n² determinant is ≢ 0 in ℤ[y]/(h, ℓ^(k+1))
  Lean 4 core plus lang/LGLGal; definitions, no axioms.
-/
import lang.LGLGal

namespace GalRepW

open NumField GalFin GalRep SatakeT LGLGal

/-- a ≡ b in ℤ[y]/(h, m): a − b ≡ h u (mod m) for some u. -/
def EqW (h : ZP) (m : Int) (a b : ZP) : Prop :=
  Exists fun u : ZP => PEqMod m (addZ a (negZ b)) (mulZ h u)

/-- the entry i of a list, d past the end. -/
def nthL {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: l, i + 1 => nthL d l i

/-- matrices over ℤ[y], as lists of rows. -/
abbrev MatW := List (List ZP)

/-- the entry (i, j) (0 outside the list). -/
def entW (A : MatW) (i j : Nat) : ZP := nthL [] (nthL [] A i) j

/-- the dot product of two lists over ℤ[y]. -/
def dotW : List ZP → List ZP → ZP
  | x :: xs, y :: ys => addZ (mulZ x y) (dotW xs ys)
  | [], _ => []
  | _ :: _, [] => []

/-- the column j of A. -/
def colW (A : MatW) (j : Nat) : List ZP := A.map (fun r => nthL [] r j)

/-- the product A · B, B with n columns. -/
def mmW (n : Nat) (A B : MatW) : MatW := A.map (fun r => (List.range n).map (fun j => dotW r (colW B j)))

/-- the n × n identity matrix over ℤ[y]. -/
def idW (n : Nat) : MatW :=
  (List.range n).map (fun i => (List.range n).map (fun j => if i == j then [1] else []))

/-- A has n rows, each of length n. -/
def SqDimsW (n : Nat) (A : MatW) : Prop := A.length = n ∧ ∀ row, row ∈ A → row.length = n

/-- A ≡ B entrywise in ℤ[y]/(h, m), with the same number of rows. -/
def MatEqW (h : ZP) (m : Int) (A B : MatW) : Prop :=
  A.length = B.length ∧ ∀ i j : Nat, EqW h m (entW A i j) (entW B i j)

/-- **a representation of Gal(L/F) on (W/ℓ^k)^n**. -/
structure LevelRepW (F : NF) (ℓ n k : Nat) (h : ZP) where
  L : NF
  ι : Emb F L
  gal : GalExt F L ι
  rho : Nat → MatW
  dims : ∀ i, SqDimsW n (rho i)
  inv : ∀ i, i < gal.G.length → Exists fun B : MatW => SqDimsW n B ∧
    MatEqW h (Int.ofNat (ℓ ^ k)) (mmW n (rho i) B) (idW n) ∧ MatEqW h (Int.ofNat (ℓ ^ k)) (mmW n B (rho i)) (idW n)
  hom : ∀ a b c : Nat, ∀ ha : a < gal.G.length, ∀ hb : b < gal.G.length, ∀ hc : c < gal.G.length,
    IsComp (gal.G.get ⟨a, ha⟩) (gal.G.get ⟨b, hb⟩) (gal.G.get ⟨c, hc⟩) →
      MatEqW h (Int.ofNat (ℓ ^ k)) (rho c) (mmW n (rho a) (rho b))

/-- **a continuous representation G_F → GL_n(W)**, W = ℤ_ℓ[y]/(h), as the compatible family of its reductions. -/
structure GalRepW (F : NF) (ℓ n : Nat) (h : ZP) where
  lev : (k : Nat) → LevelRepW F ℓ n (k + 1) h
  j : (k : Nat) → Emb (lev k).L (lev (k + 1)).L
  over : ∀ k, EmbOver (j k) (lev k).ι (lev (k + 1)).ι
  compat : ∀ k a b : Nat, ∀ ha : a < (lev (k + 1)).gal.G.length, ∀ hb : b < (lev k).gal.G.length,
    Restricts (j k) ((lev (k + 1)).gal.G.get ⟨a, ha⟩) ((lev k).gal.G.get ⟨b, hb⟩) →
      MatEqW h (Int.ofNat (ℓ ^ (k + 1))) ((lev (k + 1)).rho a) ((lev k).rho b)

/-- polynomials in X over ℤ[y] (lowest degree first). -/
abbrev XP := List ZP

def addX : XP → XP → XP
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => addZ a b :: addX p q

/-- c · p for c ∈ ℤ[y]. -/
def scX (c : ZP) (p : XP) : XP := p.map (fun a => mulZ c a)

def mulX : XP → XP → XP
  | [], _ => []
  | a :: p, q => addX (scX a q) ([] :: mulX p q)

/-- Σ_j (−1)^j r_j · minor_j. -/
def lapSumW (minor : Nat → XP) : List XP → Nat → XP
  | [], _ => []
  | c :: r, j => addX (scX [if j % 2 == 0 then 1 else -1] (mulX c (minor j))) (lapSumW minor r (j + 1))

/-- the determinant of a square matrix over ℤ[y][X] (Laplace along the first row; fuel: the size). -/
def detX : Nat → List (List XP) → XP
  | 0, _ => [[1]]
  | _ + 1, [] => [[1]]
  | m + 1, r :: rs => lapSumW (fun j => detX m (rs.map (fun row => dropAt row j))) r 0

/-- X I − A. -/
def xMinusW (n : Nat) (A : MatW) : List (List XP) :=
  (List.range n).map (fun i => (List.range n).map (fun j =>
    if i == j then [negZ (entW A i j), [1]] else [negZ (entW A i j)]))

/-- det (X I − A) over ℤ[y]. -/
def charPolyW (n : Nat) (A : MatW) : XP := detX n (xMinusW n A)

/-- an integer polynomial as a polynomial over ℤ[y] (constant in y). -/
def liftX (P : ZP) : XP := P.map (fun a => [a])

/-- p ≡ q coefficientwise in ℤ[y]/(h, m). -/
def XEqW (h : ZP) (m : Int) (p q : XP) : Prop := ∀ i, EqW h m (nthL [] p i) (nthL [] q i)

/-- ρ has Frobenius polynomial P at v (every level, every prime over v, every Frobenius there). -/
def HasFrobPolyW {F : NF} {ℓ n : Nat} {h : ZP} (ρ : GalRepW F ℓ n h) (v : Place F) (P : ZP) : Prop :=
  ∀ k : Nat, ∀ Pa : PrimeAbove F (ρ.lev k).L (ρ.lev k).ι v, ∀ a : Nat, ∀ ha : a < (ρ.lev k).gal.G.length,
    Frob Pa ((ρ.lev k).gal.G.get ⟨a, ha⟩) →
      XEqW h (Int.ofNat (ℓ ^ (k + 1))) (charPolyW n ((ρ.lev k).rho a)) (liftX P)

/-- ρ is unramified at v (as LGLGal.Unram). -/
def UnramW {F : NF} {ℓ n : Nat} {h : ZP} (ρ : GalRepW F ℓ n h) (v : Place F) : Prop :=
  (∀ k : Nat, Exists fun _ : PrimeAbove F (ρ.lev k).L (ρ.lev k).ι v => True) ∧
    ∀ k : Nat, ∀ Pa : PrimeAbove F (ρ.lev k).L (ρ.lev k).ι v,
      Exists fun a : Nat => Exists fun ha : a < (ρ.lev k).gal.G.length => Frob Pa ((ρ.lev k).gal.G.get ⟨a, ha⟩)

/-- ρ matches the Hecke eigen-system t at almost all places (as LGLGal.GalMatch). -/
def GalMatchW {F : NF} {ℓ n : Nat} {h : ZP} (ρ : GalRepW F ℓ n h) (t : Place F → Nat → Int) : Prop :=
  Exists fun S : List Nat => ∀ v : Place F, (v.p ∈ S → False) →
    UnramW ρ v ∧ HasFrobPolyW ρ v (heckeChar n (normP v) (t v))

/-- **h is irreducible over ℚ_ℓ**: monic of degree ≥ 1, and for some N it has no factorisation into monic factors of
  positive degree modulo ℓ^(N+1). Factorisations over ℤ_ℓ reduce to every modulus, and conversely (Hensel) one
  modulo ℓ^(N+1) with N large compared to v_ℓ(disc h) lifts, so this is irreducibility over ℤ_ℓ (Gauss: over ℚ_ℓ).
  Ramified extensions are allowed (e.g. Eisenstein h); with h the minimal polynomial of a generator of O_E
  (O_E is monogenic over ℤ_ℓ) the ring ℤ_ℓ[y]/(h) is O_E, so every finite extension E/ℚ_ℓ occurs. -/
def CoefIrr (ℓ : Nat) (h : ZP) : Prop :=
  Monic h ∧ 1 ≤ degZ h ∧ Exists fun N : Nat => ∀ a b : ZP, Monic a → Monic b →
    PEqMod (Int.ofNat (ℓ ^ (N + 1))) (mulZ a b) h → degZ a = 0 ∨ degZ b = 0

/-- the n² entries of A, row by row. -/
def flatW (n : Nat) (A : MatW) : List ZP :=
  (List.range n).flatMap (fun i => (List.range n).map (fun j => entW A i j))

/-- **ρ is absolutely irreducible** (Burnside: the images span M_n(E)): at some level k there are n² group
  elements whose images, flattened to rows, have determinant ≢ 0 in ℤ[y]/(h, ℓ^(k+1)). -/
def AbsIrrW {F : NF} {ℓ n : Nat} {h : ZP} (ρ : GalRepW F ℓ n h) : Prop :=
  Exists fun k : Nat => Exists fun idx : List Nat => idx.length = n * n ∧
    (∀ a, a ∈ idx → a < (ρ.lev k).gal.G.length) ∧
    (EqW h (Int.ofNat (ℓ ^ (k + 1)))
      (nthL [] (detX (n * n) (idx.map (fun a => (flatW n ((ρ.lev k).rho a)).map (fun z => [z])))) 0) [] → False)

end GalRepW

#print axioms GalRepW.EqW
#print axioms GalRepW.nthL
#print axioms GalRepW.entW
#print axioms GalRepW.dotW
#print axioms GalRepW.colW
#print axioms GalRepW.mmW
#print axioms GalRepW.idW
#print axioms GalRepW.SqDimsW
#print axioms GalRepW.MatEqW
#print axioms GalRepW.LevelRepW
#print axioms GalRepW.GalRepW
#print axioms GalRepW.addX
#print axioms GalRepW.scX
#print axioms GalRepW.mulX
#print axioms GalRepW.lapSumW
#print axioms GalRepW.detX
#print axioms GalRepW.xMinusW
#print axioms GalRepW.charPolyW
#print axioms GalRepW.liftX
#print axioms GalRepW.XEqW
#print axioms GalRepW.HasFrobPolyW
#print axioms GalRepW.UnramW
#print axioms GalRepW.GalMatchW
#print axioms GalRepW.CoefIrr
#print axioms GalRepW.flatW
#print axioms GalRepW.AbsIrrW
