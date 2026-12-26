/-
  lang/SCBExtCorr — SC_MAP step S11-B6 / S4g route G5 (Lefschetz standard conjecture B for the exterior model of an
  abelian variety, from algebraicity hypotheses). The exterior algebra Λ^*(R^(2g)) on the block of indices below 4^g
  (lang/SCBExtFin) with Poincaré matrix δ = matOf id, Lefschetz operator L = LN, degrees = weights wtN and d = g is a
  CorrData (extC). For any predicate Alg on Künneth matrices closed under sums, compositions and scalars, if the matrices
  of id, L and Λ are algebraic, then (lang/SCBLinMat.act_matOf with the locality of lang/SCBExtFin)
      DiagAx, LAx and AlgOp Λ hold                                                   (ext_diag, ext_LAx, ext_ΛAlg)
  and lang/SCBSurjSl2.lefB_sl2 with the sl2 data of lang/SCBExtHL gives B over any commutative ring with 1, 2, 3, …
  invertible:
      LefB extC                                                                       (ext_lefB)
  For an abelian variety the open inputs are: H^*(A) ≅ Λ^*(H^1) with the polarisation as ω (S4e), and Λ algebraic
  (Lieberman: Λ = σ L σ with σ the Hodge star, lang/SCBExtStar).
    extC, id_loc, L_loc, Λ_loc, ext_diag, ext_LAx, ext_ΛAlg, ext_lefB
  Lean 4 core plus lang/SCBExtHL, lang/SCBExtFin, lang/SCBLinMat; proofs by hand, no axioms.
-/
import lang.SCBExtHL
import lang.SCBExtFin
import lang.SCBLinMat

namespace SCBExtCorr

open DetChain LibRing LibSum SCBDef SCBInv SCBLag SCBStringR SCBExtNat SCBExtHL SCBExtFin SCBLinMat
open SCBEig (ofN)

section
variable {R : Type} (K : CRing R)

/-- the exterior model as correspondence data. -/
def extC (g : Nat) (Alg : (Nat → Nat → R) → Prop) : CorrData R where
  n := p4 g
  P := matOf K (fun w => w)
  Alg := Alg
  L := LN K g
  Deg := fun i v => HomR K (wtN g) i v
  d := g

theorem id_loc (g : Nat) : Loc (p4 g) (fun w : Nat → R => w) := fun _ _ h k hk => h k hk

theorem L_loc (g : Nat) : Loc (p4 g) (LN K g) := fun v w h i hi => LN_loc K g v w h i hi

theorem Λ_loc (g : Nat) : Loc (p4 g) (ΛN K g) := fun v w h i hi => ΛN_loc K g v w h i hi

theorem ext_diag (g : Nat) (Alg : (Nat → Nat → R) → Prop) (hI : Alg (matOf K (fun w => w))) :
    DiagAx (toSemi K) (extC K g Alg) :=
  Exists.intro (matOf K (fun w => w)) (And.intro hI (fun v k hk =>
    act_matOf K (p4 g) (fun w => w) (id_lin K) (id_loc g) v k hk))

theorem ext_LAx (g : Nat) (Alg : (Nat → Nat → R) → Prop) (hL : Alg (matOf K (LN K g))) :
    LAx (toSemi K) (extC K g Alg) :=
  Exists.intro (matOf K (LN K g)) (And.intro hL (fun v k hk =>
    act_matOf K (p4 g) (LN K g) (lin_L K g) (L_loc K g) v k hk))

theorem ext_ΛAlg (g : Nat) (Alg : (Nat → Nat → R) → Prop) (hΛ : Alg (matOf K (ΛN K g))) :
    AlgOp (toSemi K) (extC K g Alg) (ΛN K g) :=
  Exists.intro (matOf K (ΛN K g)) (And.intro hΛ (fun v k hk =>
    act_matOf K (p4 g) (ΛN K g) (lin_Λ K g) (Λ_loc K g) v k hk))

/-- **B for the exterior model, from algebraic id, L, Λ.** -/
theorem ext_lefB (g : Nat) (Alg : (Nat → Nat → R) → Prop)
    (hC : AlgClosed (toSemi K) (extC K g Alg)) (hS : AlgScal (toSemi K) (extC K g Alg))
    (hI : Alg (matOf K (fun w => w))) (hL : Alg (matOf K (LN K g))) (hΛ : Alg (matOf K (ΛN K g)))
    (inv : Nat → R) (hinv : ∀ n, K.mul (inv n) (ofN K (n + 1)) = K.one) :
    LefB (toSemi K) (extC K g Alg) :=
  SCBSurjSl2.lefB_sl2 K (extC K g Alg) hC hS (ext_diag K g Alg hI) (ext_LAx K g Alg hL)
    (ΛN K g) (ext_ΛAlg K g Alg hΛ) (wtN g) (hbd g) (lin_L K g) (lin_Λ K g) (hLw K g) (hΛw K g)
    (fun e v hv i => hcN K g e v hv i) (hΛ0 K g) (hΛ1 K g) (fun _ _ h => h) inv hinv

end

end SCBExtCorr

#print axioms SCBExtCorr.extC
#print axioms SCBExtCorr.id_loc
#print axioms SCBExtCorr.L_loc
#print axioms SCBExtCorr.Λ_loc
#print axioms SCBExtCorr.ext_diag
#print axioms SCBExtCorr.ext_LAx
#print axioms SCBExtCorr.ext_ΛAlg
#print axioms SCBExtCorr.ext_lefB
