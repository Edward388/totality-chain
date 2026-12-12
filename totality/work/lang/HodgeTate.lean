/-
  lang/HodgeTate — Hodge–Tate weights of a de Rham representation (item P2d-6 of the LGL model table),
  on lang/DeRham.
  B_dR^+ is a discrete valuation ring with uniformiser ξ, and B_dR ⊗ V = B_dR ⊗ D_dR. The relative position of
  the lattices B_dR^+ ⊗ V and B_dR^+ ⊗ D_dR is given by elementary divisors ξ^(h_1), …, ξ^(h_n); these are the
  jumps of Fil^i D_dR = D_dR ∩ ξ^i (B_dR^+ ⊗ V), i.e. the Hodge–Tate weights at the place ι (for the coefficient
  embedding fixed by Z). For a period matrix M = M'/ξ^r (columns: a basis of D_dR in the basis of V):
      M' = A · diag(ξ^(e_1), …, ξ^(e_n)) · B,  A, B ∈ GL_n(B_dR^+),  h_i = e_i − r.
  M is determined up to M ↦ M C with C ∈ GL_n(F_v ⊗ W) ⊂ GL_n(B_dR^+), so the multiset {h_i} does not depend on M.
  Convention check: for ℚ_ℓ(1) (ρ = χ_cyc, σ(t) = χ(σ) t), M = 1/t and t/ξ is a unit, so its weight is −1.
    PeriodMat               the period-matrix condition of DeRham.DeRhamAt with r and M exposed
    deRhamAt_iff            DeRhamAt ↔ ∃ r M, PeriodMat r M (by definition)
    InvPlus                 A is invertible over B_dR^+ (levelwise A A' = I and A' A = I)
    HTWeights … hs          ρ is de Rham at ι with Hodge–Tate weights hs (a list of n integers)
  Lean 4 core plus lang/DeRham; definitions and one theorem, no axioms.
-/
import lang.DeRham

namespace HodgeTate

open NumField GalFin GalRep GalRepW AlgClos Tilt ThetaL BdR GalQl RhoLocal DeRham

/-- the period-matrix condition of DeRhamAt for a given r and M'. -/
def PeriodMat {ℓ : Nat} (T : Tower ℓ) (f : TiltElt T) {F : NF} {n : Nat} {hc : ZP} (ρ : GalRepW F ℓ n hc)
    (ι : LocalEmb T ρ) {c : CoefEmb T hc} (Z : LiftZ T f hc c) (r : Nat) (M : Nat → Nat → BPlus T f) : Prop :=
  (Exists fun s : Nat => Exists fun M2 : Nat → Nat → BPlus T f => ∀ lv i j, i < n → j < n →
      EqPlusM T f lv (sumPM T (fun t => mulPM T ((M i t).x lv) ((M2 t j).x lv)) n)
        (if i == j then xiPM T f s else intPM T 0)) ∧
    Exists fun N : Nat => ∀ σ : GalQl T, ∀ lv k a, RestrictsL T ρ ι σ k a → ∀ i j, i < n → j < n →
      EqPlusMk T f lv (k + 1) N
        (mulPM T (sumPM T (fun t => mulPM T (evalPM T (Z.Z.x lv) (entW ((ρ.lev k).rho a) i t))
          (actPM σ ((M t j).x lv))) n) (xiPM T f r))
        (mulPM T ((M i j).x lv) (sxiPM σ f r))

theorem deRhamAt_iff {ℓ : Nat} (T : Tower ℓ) (f : TiltElt T) {F : NF} {n : Nat} {hc : ZP} (ρ : GalRepW F ℓ n hc)
    (ι : LocalEmb T ρ) {c : CoefEmb T hc} (Z : LiftZ T f hc c) :
    DeRhamAt T f ρ ι Z ↔ Exists fun r : Nat => Exists fun M : Nat → Nat → BPlus T f => PeriodMat T f ρ ι Z r M :=
  Iff.rfl

/-- the identity matrix entry as a representative. -/
def idPM {ℓ : Nat} (T : Tower ℓ) (i j : Nat) : BPlusM T := if i == j then intPM T 1 else intPM T 0

/-- A is invertible over B_dR^+. -/
def InvPlus {ℓ : Nat} (T : Tower ℓ) (f : TiltElt T) (n : Nat) (A : Nat → Nat → BPlus T f) : Prop :=
  Exists fun A2 : Nat → Nat → BPlus T f => ∀ lv i j, i < n → j < n →
    EqPlusM T f lv (sumPM T (fun t => mulPM T ((A i t).x lv) ((A2 t j).x lv)) n) (idPM T i j) ∧
    EqPlusM T f lv (sumPM T (fun t => mulPM T ((A2 i t).x lv) ((A t j).x lv)) n) (idPM T i j)

/-- the i-th entry of a list of naturals (0 past the end). -/
def nthN : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, i + 1 => nthN l i

/-- **ρ is de Rham at ι with Hodge–Tate weights hs**: a period matrix M = M'/ξ^r and A, B ∈ GL_n(B_dR^+), exponents
  e with M' = A diag(ξ^(e_t)) B and hs = [e_t − r]. -/
def HTWeights {ℓ : Nat} (T : Tower ℓ) (f : TiltElt T) {F : NF} {n : Nat} {hc : ZP} (ρ : GalRepW F ℓ n hc)
    (ι : LocalEmb T ρ) {c : CoefEmb T hc} (Z : LiftZ T f hc c) (hs : List Int) : Prop :=
  Exists fun r : Nat => Exists fun M : Nat → Nat → BPlus T f => PeriodMat T f ρ ι Z r M ∧
    Exists fun e : List Nat => e.length = n ∧ hs = e.map (fun x => Int.ofNat x - Int.ofNat r) ∧
    Exists fun A : Nat → Nat → BPlus T f => Exists fun B : Nat → Nat → BPlus T f =>
      InvPlus T f n A ∧ InvPlus T f n B ∧ ∀ lv i j, i < n → j < n →
        EqPlusM T f lv ((M i j).x lv)
          (sumPM T (fun t => mulPM T (mulPM T ((A i t).x lv) (xiPM T f (nthN e t))) ((B t j).x lv)) n)

/-- **HT weights at every place above ℓ**: hsOf ι c gives the weights expected at ι (and coefficient embedding c). -/
def HTWeightsW {F : NF} {ℓ n : Nat} {hc : ZP} (ρ : GalRepW F ℓ n hc)
    (hsOf : ∀ T : Tower ℓ, LocalEmb T ρ → CoefEmb T hc → List Int) : Prop :=
  ∀ T : Tower ℓ, ∀ f : TiltElt T, EllFlat T f → ∀ ι : LocalEmb T ρ, ∀ c : CoefEmb T hc, ∀ Z : LiftZ T f hc c,
    HTWeights T f ρ ι Z (hsOf T ι c)

end HodgeTate

#print axioms HodgeTate.PeriodMat
#print axioms HodgeTate.deRhamAt_iff
#print axioms HodgeTate.idPM
#print axioms HodgeTate.InvPlus
#print axioms HodgeTate.nthN
#print axioms HodgeTate.HTWeights
#print axioms HodgeTate.HTWeightsW
