/-
  lang/RhoLocal — restricting an ℓ-adic representation to a decomposition group at ℓ and putting its
  coefficients and Q̄_ℓ into B_dR^+ (item P2d-5 (c)(d) of the LGL model table), on lang/GalQl.
  A place above ℓ is a choice of embeddings ι_k : L_k → Q̄_ℓ (into the tower), compatible with the embeddings
  j_k : L_k → L_(k+1) of the representation; all places arise this way. σ ∈ G_(ℚ_ℓ) restricts to g ∈ Gal(L_k/F)
  when σ ∘ ι_k = ι_k ∘ g; it does so for some g exactly when σ fixes ι(F) (σ ∈ G_(F_v)).
  Q̄_ℓ ⊂ B_dR^+: y_m goes to the unique root Y of h_m in B_dR^+ with θ(Y) = y_m (Hensel, h_m separable);
  the coefficient ring W = ℤ_ℓ[z]/(h_W) goes to Q̄_ℓ by a root sequence of h_W.
    LocalEmb T ρ             embeddings ι_k of the fields L_k into the tower, compatible with ρ.j
    RestrictsL T ρ ι σ k a   σ restricts along ι_k to the a-th element of Gal(L_k/F)
    CoefEmb T hW             W = ℤ_ℓ[z]/(hW) → Q̄_ℓ: a level and a root sequence of hW
    addPM, mulPM, intPM      operations on representatives a/ℓ^d of (A_inf/ξ^m)[1/ℓ]
    evalPM p x               an integer polynomial evaluated at x
    LiftY T f m              the root Y of h_m in B_dR^+ with θ(Y) = y_m
  Lean 4 core plus lang/GalQl; definitions, no axioms.
-/
import lang.GalQl

namespace RhoLocal

open NumField GalFin GalRep GalRepW AlgClos Tilt ThetaL BdR GalQl

/-- **a place above ℓ**: embeddings L_k → K_(lev k) (a root sequence r k of L_k's polynomial), compatible with
  j_k : β_k ↦ e(β_(k+1))/d, i.e. d · ι_k(β_k) = e(ι_(k+1)(β_(k+1))) modulo every ℓ^N. -/
structure LocalEmb {ℓ : Nat} (T : Tower ℓ) {F : NF} {n : Nat} {hc : ZP} (ρ : GalRepW F ℓ n hc) where
  lev : Nat → Nat
  r : Nat → Nat → ZP
  root : ∀ k, RootSeq ℓ (ρ.lev k).L.f (T.h (lev k)) (r k)
  compat : ∀ k N, EqK T N ⟨lev k, scZ (Int.ofNat (ρ.j k).d) (r k N)⟩ ⟨lev (k + 1), hcomp (ρ.j k).e (r (k + 1) N) 1⟩

/-- σ ∘ ι_k = ι_k ∘ g_a: g_a.d · σ(ι_k β) = g_a.s(ι_k β) modulo every ℓ^N. -/
def RestrictsL {ℓ : Nat} (T : Tower ℓ) {F : NF} {n : Nat} {hc : ZP} (ρ : GalRepW F ℓ n hc) (ι : LocalEmb T ρ)
    (σ : GalQl T) (k a : Nat) : Prop :=
  Exists fun ha : a < (ρ.lev k).gal.G.length => ∀ N,
    EqK T N (actK σ N ⟨ι.lev k, scZ (Int.ofNat ((ρ.lev k).gal.G.get ⟨a, ha⟩).d) (ι.r k N)⟩)
      ⟨ι.lev k, hcomp ((ρ.lev k).gal.G.get ⟨a, ha⟩).s (ι.r k N) 1⟩

/-- the coefficients W = ℤ_ℓ[z]/(hW) inside Q̄_ℓ: z ↦ an ℓ-adic root w of hW at some level. -/
structure CoefEmb {ℓ : Nat} (T : Tower ℓ) (hW : ZP) where
  lev : Nat
  w : Nat → ZP
  root : RootSeq ℓ hW (T.h lev) w

/-- n · 1 in A_inf. -/
def natA {ℓ : Nat} (T : Tower ℓ) : Nat → AinfElt T
  | 0 => zeroA T
  | n + 1 => ainfAdd T (natA T n) (oneA T)

/-- an integer in A_inf. -/
def intA {ℓ : Nat} (T : Tower ℓ) : Int → AinfElt T
  | Int.ofNat n => natA T n
  | Int.negSucc n => ainfNeg T (natA T (n + 1))

/-- a/ℓ^d + b/ℓ^e = (ℓ^e a + ℓ^d b)/ℓ^(d+e). -/
def addPM {ℓ : Nat} (T : Tower ℓ) (x y : BPlusM T) : BPlusM T :=
  ⟨x.d + y.d, ainfAdd T (ainfSc T y.d x.a) (ainfSc T x.d y.a)⟩

/-- (a/ℓ^d)(b/ℓ^e) = ab/ℓ^(d+e). -/
def mulPM {ℓ : Nat} (T : Tower ℓ) (x y : BPlusM T) : BPlusM T := ⟨x.d + y.d, ainfMul T x.a y.a⟩

def intPM {ℓ : Nat} (T : Tower ℓ) (c : Int) : BPlusM T := ⟨0, intA T c⟩

/-- p(x) by Horner (p lowest degree first). -/
def evalPM {ℓ : Nat} (T : Tower ℓ) (x : BPlusM T) : ZP → BPlusM T
  | [] => intPM T 0
  | c :: p => addPM T (intPM T c) (mulPM T x (evalPM T x p))

/-- **y_m inside B_dR^+**: Y ∈ B_dR^+ with h_m(Y) = 0 and θ(Y) = y_m (θ(a)/ℓ^d ≡ y_m, i.e. θ(a) ≡ ℓ^d y_m). -/
structure LiftY {ℓ : Nat} (T : Tower ℓ) (f : TiltElt T) (m : Nat) where
  Y : BPlus T f
  root : ∀ lv, EqPlusM T f lv (evalPM T (Y.x lv) (T.h m)) (intPM T 0)
  theta : ∀ lv k, EqK T k (thetaK T k (Y.x (lv + 1)).a) ⟨m, [0, Int.ofNat (ℓ ^ (Y.x (lv + 1)).d)]⟩

end RhoLocal

#print axioms RhoLocal.LocalEmb
#print axioms RhoLocal.RestrictsL
#print axioms RhoLocal.CoefEmb
#print axioms RhoLocal.natA
#print axioms RhoLocal.intA
#print axioms RhoLocal.addPM
#print axioms RhoLocal.mulPM
#print axioms RhoLocal.intPM
#print axioms RhoLocal.evalPM
#print axioms RhoLocal.LiftY
