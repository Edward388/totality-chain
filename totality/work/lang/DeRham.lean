/-
  lang/DeRham — de Rham ℓ-adic representations (item P2d-5 (e) of the LGL model table), on lang/RhoLocal.
  Fontaine: ρ|_(G_(F_v)) is de Rham iff dim D_dR = n iff there is a period matrix M ∈ GL_n(B_dR ⊗ W) with
  ρ(σ) σ(M) = M for all σ ∈ G_(F_v) (its columns form a B_dR-basis of (B_dR ⊗ V)^(G_(F_v)), B_dR^(G) = F_v).
  Written in B_dR^+: M = M'/ξ^r, and σ(ξ) ≠ ξ, so the condition is ρ(σ) σ(M') ξ^r = M' σ(ξ)^r, and M ∈ GL_n(B_dR)
  means M' M'' = ξ^s I for some M'' over B_dR^+.
  ρ(σ) is known modulo ℓ^(k+1) at level k; A_inf/ξ^m is ℓ-adically separated, so an equality in (A_inf/ξ^m)[1/ℓ]
  holds iff, for one N, it holds modulo ℓ^k A_inf for every k (EqPlusMk). The coefficients z of W enter through
  a root Z of h_W in B_dR^+ (θ(Z) = the chosen ℓ-adic root w).
  Quantifier order: r, M (and its inverse up to ξ^s, an exact equality at every level m, i.e. in B_dR) and one
  slack N are chosen first; then the equation is required for all σ, m, k. A_inf/ξ^m is ℓ-torsion-free, so for an
  exact period matrix N = 0 already works; a uniform N is therefore no weakening.
    EqPlusMk T f m k N x y   ℓ^N (ℓ^e a − ℓ^d b) ∈ ξ^m A_inf + ℓ^k A_inf
    LiftZ T f hW c           Z ∈ B_dR^+ with hW(Z) = 0 and θ(Z) = w (c : CoefEmb)
    sumPM, matEntry          Σ_(t<n) and the (i, j) entry of ρ_k(g_a)(Z) · σ(M')
    DeRhamAt                 the period-matrix condition at the place ι
    DeRhamW ρ                de Rham at every place above ℓ (every tower, place, ℓ♭, coefficient embedding)
  Lean 4 core plus lang/RhoLocal; definitions, no axioms.
-/
import lang.RhoLocal

namespace DeRham

open NumField GalFin GalRep GalRepW AlgClos Tilt ThetaL BdR GalQl RhoLocal

/-- equality in (A_inf/ξ^m)[1/ℓ] modulo ℓ^k, with ℓ-denominator slack N. -/
def EqPlusMk {ℓ : Nat} (T : Tower ℓ) (f : TiltElt T) (m k N : Nat) (x y : BPlusM T) : Prop :=
  Exists fun c : AinfElt T => Exists fun u : AinfElt T => IsAinf T c ∧ IsAinf T u ∧
    EqA T (ainfSc T N (ainfSub T (ainfSc T y.d x.a) (ainfSc T x.d y.a)))
      (ainfAdd T (ainfMul T (ainfPow T (xiA T f) m) c) (ainfSc T k u))

/-- the coefficient z inside B_dR^+: a root Z of hW with θ(Z) ≡ w (the chosen ℓ-adic root). -/
structure LiftZ {ℓ : Nat} (T : Tower ℓ) (f : TiltElt T) (hW : ZP) (c : CoefEmb T hW) where
  Z : BPlus T f
  root : ∀ lv, EqPlusM T f lv (evalPM T (Z.x lv) hW) (intPM T 0)
  theta : ∀ lv k, EqK T k (thetaK T k (Z.x (lv + 1)).a)
    ⟨c.lev, scZ (Int.ofNat (ℓ ^ (Z.x (lv + 1)).d)) (c.w k)⟩

/-- Σ_(t<n) g t. -/
def sumPM {ℓ : Nat} (T : Tower ℓ) (g : Nat → BPlusM T) : Nat → BPlusM T
  | 0 => intPM T 0
  | t + 1 => addPM T (sumPM T g t) (g t)

/-- ξ^r as a representative. -/
def xiPM {ℓ : Nat} (T : Tower ℓ) (f : TiltElt T) (r : Nat) : BPlusM T := ⟨0, ainfPow T (xiA T f) r⟩

/-- σ(ξ)^r as a representative. -/
def sxiPM {ℓ : Nat} {T : Tower ℓ} (σ : GalQl T) (f : TiltElt T) (r : Nat) : BPlusM T :=
  ⟨0, ainfPow T (actA σ (xiA T f)) r⟩

/-- **de Rham at the place ι**: a period matrix M = M'/ξ^r, invertible in B_dR, with ρ(σ) σ(M) = M
  for every σ ∈ G_(F_v) (σ restricting along ι at every level k). -/
def DeRhamAt {ℓ : Nat} (T : Tower ℓ) (f : TiltElt T) {F : NF} {n : Nat} {hc : ZP} (ρ : GalRepW F ℓ n hc)
    (ι : LocalEmb T ρ) {c : CoefEmb T hc} (Z : LiftZ T f hc c) : Prop :=
  Exists fun r : Nat => Exists fun M : Nat → Nat → BPlus T f =>
    (Exists fun s : Nat => Exists fun M2 : Nat → Nat → BPlus T f => ∀ lv i j, i < n → j < n →
      EqPlusM T f lv (sumPM T (fun t => mulPM T ((M i t).x lv) ((M2 t j).x lv)) n)
        (if i == j then xiPM T f s else intPM T 0)) ∧
    Exists fun N : Nat => ∀ σ : GalQl T, ∀ lv k a, RestrictsL T ρ ι σ k a → ∀ i j, i < n → j < n →
      EqPlusMk T f lv (k + 1) N
        (mulPM T (sumPM T (fun t => mulPM T (evalPM T (Z.Z.x lv) (entW ((ρ.lev k).rho a) i t))
          (actPM σ ((M t j).x lv))) n) (xiPM T f r))
        (mulPM T ((M i j).x lv) (sxiPM σ f r))

/-- **ρ is de Rham at ℓ**: at every place above ℓ, for every tower, ℓ♭ and coefficient embedding.
  (Meaningful only together with the existence of a tower: LGL model table row 18.) -/
def DeRhamW {F : NF} {ℓ n : Nat} {hc : ZP} (ρ : GalRepW F ℓ n hc) : Prop :=
  ∀ T : Tower ℓ, ∀ f : TiltElt T, EllFlat T f → ∀ ι : LocalEmb T ρ, ∀ c : CoefEmb T hc, ∀ Z : LiftZ T f hc c,
    DeRhamAt T f ρ ι Z

end DeRham

#print axioms DeRham.EqPlusMk
#print axioms DeRham.LiftZ
#print axioms DeRham.sumPM
#print axioms DeRham.xiPM
#print axioms DeRham.sxiPM
#print axioms DeRham.DeRhamAt
#print axioms DeRham.DeRhamW
