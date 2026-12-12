/-
  lang/GalFin — finite Galois extensions of a number field and Frobenius elements (second rung of the LGL statement).
  L = ℚ[y]/(h) and F = ℚ[x]/(f) are number fields (NumField.NF); β = y mod h.
    hcomp e s d           the numerator of e(s/d): Σ e_i s^i d^(m−i) (m = deg e), so e(s/d) = hcomp e s d / d^m
    Emb F L               an embedding F → L: α ↦ e(β)/d with f(e(β)/d) = 0 in L
    Aut L                 an automorphism of L: β ↦ s(β)/d with h(s(β)/d) = 0 in L (L = ℚ(β), so a root of h in L
                          determines a field automorphism)
    FixE                  σ fixes the image of F: e(σβ) = e(β)
    SameAut, autComp      equality and composition (σ ∘ τ)(β) = t(σβ)/d_τ
    GalExt F L ι G        L/F is Galois with group G: G lists F-automorphisms, pairwise different, with
                          #G = deg h / deg f = [L : F], and contains every F-automorphism
    PrimeAbove            a prime 𝔓 = (p, H) of L at a good prime p for h, over the place v = (p, g) of F: H | g(e/d)
    Frob v 𝔓 σ            σ is the Frobenius at 𝔓: σ(β) ≡ β^(N v) (mod 𝔓), i.e. s ≡ d y^(Nv) mod (p, H), p ∤ d
  Lean 4 core only; definitions, no axioms.
-/
import lang.NumField

namespace GalFin

open NumField

/-- the power p^k. -/
def powZ (p : ZP) : Nat → ZP
  | 0 => [1]
  | k + 1 => mulZ p (powZ p k)

/-- Σ e_i s^i d^(m−i), m = the length of e minus 1 (fuel: the coefficient list). -/
def hcompAux (s : ZP) (d : Int) : ZP → Nat → ZP
  | [], _ => []
  | c :: e, i => addZ (scZ (c * d ^ (e.length)) (powZ s i)) (hcompAux s d e (i + 1))

/-- the numerator of e(s/d). -/
def hcomp (e s : ZP) (d : Int) : ZP := hcompAux s d e 0

/-- zero in L = ℚ[y]/(h). -/
def ZeroIn (h p : ZP) : Prop := PEq (reduce h p) []

/-- congruence in L. -/
def EqIn (h p q : ZP) : Prop := ZeroIn h (addZ p (negZ q))

/-- an embedding F → L, α ↦ e(β)/d. -/
structure Emb (F L : NF) where
  e : ZP
  d : Nat
  pos : 1 ≤ d
  root : ZeroIn L.f (hcomp F.f e (Int.ofNat d))

/-- an automorphism of L, β ↦ s(β)/d. -/
structure Aut (L : NF) where
  s : ZP
  d : Nat
  pos : 1 ≤ d
  root : ZeroIn L.f (hcomp L.f s (Int.ofNat d))

/-- σ fixes the image of F: e(σβ)/d_ι = e(β)/d_ι, i.e. hcomp e s d_σ ≡ d_σ^m e (mod h), m = deg e. -/
def FixE {F L : NF} (ι : Emb F L) (σ : Aut L) : Prop :=
  EqIn L.f (hcomp ι.e σ.s (Int.ofNat σ.d)) (scZ ((Int.ofNat σ.d) ^ (ι.e.length - 1)) ι.e)

/-- σ = τ: s_σ d_τ ≡ s_τ d_σ (mod h). -/
def SameAut {L : NF} (σ τ : Aut L) : Prop := EqIn L.f (scZ (Int.ofNat τ.d) σ.s) (scZ (Int.ofNat σ.d) τ.s)

/-- the numerator and denominator of (σ ∘ τ)(β) = t(σβ)/d_τ = hcomp t s d_σ / (d_σ^m d_τ). -/
def compND {L : NF} (σ τ : Aut L) : ZP × Nat := (hcomp τ.s σ.s (Int.ofNat σ.d), σ.d ^ (τ.s.length - 1) * τ.d)

/-- ρ is the composite σ ∘ τ. -/
def IsComp {L : NF} (σ τ ρ : Aut L) : Prop :=
  EqIn L.f (scZ (Int.ofNat (compND σ τ).2) ρ.s) (scZ (Int.ofNat ρ.d) (compND σ τ).1)

/-- **L/F Galois with group G**: G is a list of pairwise different F-automorphisms containing every F-automorphism,
  of length [L : F] = deg h / deg f. -/
structure GalExt (F L : NF) (ι : Emb F L) where
  G : List (Aut L)
  fix : ∀ σ, σ ∈ G → FixE ι σ
  all : ∀ σ : Aut L, FixE ι σ → Exists fun τ => τ ∈ G ∧ SameAut σ τ
  card : G.length * degZ F.f = degZ L.f
  nodup : ∀ i j : Nat, ∀ hi : i < G.length, ∀ hj : j < G.length, SameAut (G.get ⟨i, hi⟩) (G.get ⟨j, hj⟩) → i = j

/-- the image g(e/d) numerator: a prime (p, H) of L lies over the place (p, g) of F when H divides
  hcomp g e d modulo p. -/
structure PrimeAbove (F L : NF) (ι : Emb F L) (v : Place F) where
  P : Place L
  samep : P.p = v.p
  over : DvdMod v.p P.g (hcomp v.g ι.e (Int.ofNat ι.d))

/-- reduction modulo (p, H): u ≡ 0 when u ≡ H w (mod p) for some w. -/
def ZeroModP (p : Nat) (H u : ZP) : Prop := Exists fun w : ZP => PEqMod (Int.ofNat p) u (mulZ H w)

/-- **σ is a Frobenius element at 𝔓**: p ∤ d_σ and s_σ ≡ d_σ y^(N v) (mod p, H). -/
def Frob {F L : NF} {ι : Emb F L} {v : Place F} (P : PrimeAbove F L ι v) (σ : Aut L) : Prop :=
  (∀ k : Nat, σ.d = v.p * k → False) ∧
    ZeroModP v.p P.P.g (addZ σ.s (negZ (scZ (Int.ofNat σ.d) (powZ [0, 1] (normP v)))))

end GalFin

#print axioms GalFin.powZ
#print axioms GalFin.hcompAux
#print axioms GalFin.hcomp
#print axioms GalFin.ZeroIn
#print axioms GalFin.EqIn
#print axioms GalFin.Emb
#print axioms GalFin.Aut
#print axioms GalFin.FixE
#print axioms GalFin.SameAut
#print axioms GalFin.compND
#print axioms GalFin.IsComp
#print axioms GalFin.GalExt
#print axioms GalFin.PrimeAbove
#print axioms GalFin.ZeroModP
#print axioms GalFin.Frob
