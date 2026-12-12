/-
  lang/OrdPrime — primes of a number field through an order with an integral basis (item P2c of the LGL model table).
  GalFin.PrimeAbove describes the primes over p by Dedekind–Kummer in ℤ[β] and so needs p ∤ disc(f); when p divides
  the index [O_L : ℤ[β]] for every generator β (a common index divisor) an unramified p has no such prime. Here an
  order O = ⊕ ℤ ω_k of L is given by a basis ω_k = e_k(β)/D with integer multiplication table c; when p ∤ disc(O)
  the order is p-maximal, so its primes over p are those of O_L, and O_L itself is such an order for every
  unramified p.
    IntBasis L            d = deg L elements ω_k = e_k/D, ω_0 = 1, ω_i ω_j = Σ_k c_ijk ω_k, the e_k independent
    trO, discO            Tr(ω_k) = Σ_m c_kmm, disc(O) = det(Tr(ω_i ω_j))
    GoodO B p             p ∤ disc(O)
    PrimeO B ι v          a ring map O → 𝔽_p[z]/(g) (g irreducible mod p) given by the images a_k of ω_k, onto,
                          sending ι(α) (written in the basis) to a root of g_v: a prime of O over v
    FrobO P σ             σ(O) ⊆ O (σ ω_i = Σ s_ik ω_k) and ψ(σ ω_i) ≡ ψ(ω_i)^(N v)
    UnramO, HasFrobPolyO, GalMatchO   as GalRepW.UnramW / HasFrobPolyW / GalMatchW with these primes
  Lean 4 core plus lang/GalRepW; definitions, no axioms.
-/
import lang.GalRepW

namespace OrdPrime

open NumField GalFin GalRep SatakeT LGLGal GalRepW

/-- Σ_k x_k a_k for integers x_k and polynomials a_k. -/
def lincomb : List Int → List ZP → ZP
  | [], _ => []
  | _ :: _, [] => []
  | x :: xs, a :: as => addZ (scZ x a) (lincomb xs as)

/-- Σ_(k<d) c k · a_k for an integer function c. -/
def linF (d : Nat) (c : Nat → Int) (a : List ZP) : ZP := lincomb ((List.range d).map c) a

/-- the coefficient matrix of e_0, …, e_(d−1) (row k: the coefficients of e_k below degree d). -/
def coefMat (d : Nat) (e : List ZP) : Mat := (List.range d).map (fun k => (List.range d).map (fun i => cf (nthL [] e k) i))

/-- the determinant of an integer matrix (constant term of the Laplace determinant over ℤ[X]). -/
def detI (d : Nat) (A : Mat) : Int := cf (detP d (A.map (fun r => r.map (fun a => [a])))) 0

/-- **an order of L with an integral basis**: ω_k = e_k(β)/D, ω_0 = 1, multiplication table c, full rank. -/
structure IntBasis (L : NF) where
  e : List ZP
  D : Nat
  posD : 1 ≤ D
  c : Nat → Nat → Nat → Int
  len : e.length = degZ L.f
  one : e.head? = some [Int.ofNat D]
  mul : ∀ i j, i < degZ L.f → j < degZ L.f →
    EqIn L.f (mulZ (nthL [] e i) (nthL [] e j)) (scZ (Int.ofNat D) (linF (degZ L.f) (c i j) e))
  indep : detI (degZ L.f) (coefMat (degZ L.f) e) ≠ 0

/-- Tr(ω_k) = Σ_m c_kmm. -/
def trO {L : NF} (B : IntBasis L) (k : Nat) : Int :=
  (List.range (degZ L.f)).foldl (fun acc m => acc + B.c k m m) 0

/-- disc(O) = det(Tr(ω_i ω_j)), Tr(ω_i ω_j) = Σ_k c_ijk Tr(ω_k). -/
def discO {L : NF} (B : IntBasis L) : Int :=
  detI (degZ L.f) ((List.range (degZ L.f)).map (fun i => (List.range (degZ L.f)).map (fun j =>
    (List.range (degZ L.f)).foldl (fun acc k => acc + B.c i j k * trO B k) 0)))

/-- the order is p-maximal and p is unramified in it: p ∤ disc(O). -/
def GoodO {L : NF} (B : IntBasis L) (p : Nat) : Prop := ∀ q : Int, discO B ≠ Int.ofNat p * q

/-- u ≡ w in 𝔽_p[z]/(g). -/
def EqP (p : Nat) (g u w : ZP) : Prop := ZeroModP p g (addZ u (negZ w))

/-- **a prime of O over the place v of F**: images a_k ∈ 𝔽_p[z]/(g) of ω_k (g irreducible mod p) respecting 1 and
  the multiplication table, onto (z is a combination), and ι(α) = Σ x_k ω_k is sent to a root of g_v. -/
structure PrimeO {F L : NF} (B : IntBasis L) (ι : Emb F L) (v : Place F) where
  g : ZP
  irr : IrrMod v.p g
  a : List ZP
  len : a.length = degZ L.f
  one : EqP v.p g (nthL [] a 0) [1]
  mul : ∀ i j, i < degZ L.f → j < degZ L.f →
    EqP v.p g (mulZ (nthL [] a i) (nthL [] a j)) (linF (degZ L.f) (B.c i j) a)
  onto : Exists fun x : List Int => EqP v.p g (lincomb x a) [0, 1]
  over : Exists fun x : List Int =>
    EqIn L.f (scZ (Int.ofNat B.D) ι.e) (scZ (Int.ofNat ι.d) (lincomb x B.e)) ∧
      ZeroModP v.p g (hcomp v.g (lincomb x a) 1)

/-- **σ is a Frobenius element at the prime P**: σ maps O into O (σ ω_i = Σ_k s_ik ω_k) and
  ψ(σ ω_i) ≡ ψ(ω_i)^(N v). -/
def FrobO {F L : NF} {B : IntBasis L} {ι : Emb F L} {v : Place F} (P : PrimeO B ι v) (σ : Aut L) : Prop :=
  Exists fun s : Nat → Nat → Int => ∀ i, i < degZ L.f →
    EqIn L.f (hcomp (nthL [] B.e i) σ.s (Int.ofNat σ.d))
      (scZ ((Int.ofNat σ.d) ^ ((nthL [] B.e i).length - 1)) (linF (degZ L.f) (s i) B.e)) ∧
    EqP v.p P.g (linF (degZ L.f) (s i) P.a) (powZ (nthL [] P.a i) (normP v))

/-- ρ is unramified at v: at every level some order of L_k is good at p and has a prime over v, and for every
  good order every prime over v has a Frobenius element in the group list. -/
def UnramO {F : NF} {ℓ n : Nat} {h : ZP} (ρ : GalRepW F ℓ n h) (v : Place F) : Prop :=
  (∀ k : Nat, Exists fun B : IntBasis (ρ.lev k).L => GoodO B v.p ∧
    Exists fun _ : PrimeO B (ρ.lev k).ι v => True) ∧
  ∀ k : Nat, ∀ B : IntBasis (ρ.lev k).L, GoodO B v.p → ∀ P : PrimeO B (ρ.lev k).ι v,
    Exists fun a : Nat => Exists fun ha : a < (ρ.lev k).gal.G.length => FrobO P ((ρ.lev k).gal.G.get ⟨a, ha⟩)

/-- ρ has Frobenius polynomial P at v: for every good order, prime over v and Frobenius element there. -/
def HasFrobPolyO {F : NF} {ℓ n : Nat} {h : ZP} (ρ : GalRepW F ℓ n h) (v : Place F) (Q : ZP) : Prop :=
  ∀ k : Nat, ∀ B : IntBasis (ρ.lev k).L, GoodO B v.p → ∀ P : PrimeO B (ρ.lev k).ι v,
    ∀ a : Nat, ∀ ha : a < (ρ.lev k).gal.G.length, FrobO P ((ρ.lev k).gal.G.get ⟨a, ha⟩) →
      XEqW h (Int.ofNat (ℓ ^ (k + 1))) (charPolyW n ((ρ.lev k).rho a)) (liftX Q)

/-- **ρ matches t at almost all places**, primes taken in good orders. -/
def GalMatchO {F : NF} {ℓ n : Nat} {h : ZP} (ρ : GalRepW F ℓ n h) (t : Place F → Nat → Int) : Prop :=
  Exists fun S : List Nat => ∀ v : Place F, (v.p ∈ S → False) →
    UnramO ρ v ∧ HasFrobPolyO ρ v (heckeChar n (normP v) (t v))

end OrdPrime

#print axioms OrdPrime.lincomb
#print axioms OrdPrime.linF
#print axioms OrdPrime.coefMat
#print axioms OrdPrime.detI
#print axioms OrdPrime.IntBasis
#print axioms OrdPrime.trO
#print axioms OrdPrime.discO
#print axioms OrdPrime.GoodO
#print axioms OrdPrime.EqP
#print axioms OrdPrime.PrimeO
#print axioms OrdPrime.FrobO
#print axioms OrdPrime.UnramO
#print axioms OrdPrime.HasFrobPolyO
#print axioms OrdPrime.GalMatchO
