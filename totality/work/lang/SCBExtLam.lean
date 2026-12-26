/-
  lang/SCBExtLam — SC_MAP step S11-B6 (Lieberman's step on the exterior model: Λ is algebraic when σ is). With the
  Hodge-star-type involution σ = starN of lang/SCBExtStar, Λ = σ L σ (starN_conj). The action of a Künneth matrix on
  the block below n only reads the vector below n (act_loc), σ is linear and local (star_lin, star_loc), so for any Alg
  closed under composition (AlgClosed), if the matrices of σ and L are algebraic then Λ acts like the algebraic matrix
  (S P L) P S (lang/SCKun.act_comp):
      AlgOp Λ                                                                          (ext_ΛAlg_star)
  and B for the exterior model needs only id, L and σ algebraic (ext_lefB_star, from lang/SCBExtCorr.ext_lefB).
    act_loc, star_lin, star_loc, ext_ΛAlg_star, ext_lefB_star
  Lean 4 core plus lang/SCBExtCorr; proofs by hand, no axioms.
-/
import lang.SCBExtCorr

namespace SCBExtLam

open DetChain LibRing LibSum SCBDef SCBInv SCBLag SCBExtNat SCBExtHL SCBExtFin SCBLinMat SCBExtStar SCBExtStar3
open SCBExtCorr SCKun SCBExtEnc
open SCBEig (ofN)

section
variable {R : Type} (K : CRing R)

/-- the action only reads the vector below n. -/
theorem act_loc (n : Nat) (P κ : Nat → Nat → R) (w w' : Nat → R) (h : ∀ j, j < n → w j = w' j) (k : Nat) :
    act (toSemi K) n P κ w k = act (toSemi K) n P κ w' k := by
  have hv : ∀ j, vm (toSemi K) n w P j = vm (toSemi K) n w' P j := fun j =>
    sum_congr K (fun l => K.mul (w l) (P l j)) (fun l => K.mul (w' l) (P l j)) n (fun l hl => by rw [h l hl])
  show sum (toSemi K) (fun j => K.mul (vm (toSemi K) n w P j) (κ j k)) (rng n)
    = sum (toSemi K) (fun j => K.mul (vm (toSemi K) n w' P j) (κ j k)) (rng n)
  exact sum_congr K _ _ n (fun j _ => by rw [hv j])

theorem star_lin (g : Nat) : Lin1 K (starN g) :=
  And.intro (fun v w k => starN_add K g v w k)
    (And.intro (fun c v k => starN_smul K g c v k) (fun _ _ h k => h (enc (sig (dec g k)) (tl g k))))

theorem star_loc (g : Nat) : Loc (p4 g) (starN (R := R) g) := fun v w h i hi => starN_loc g v w h i hi

/-- **Λ = σ L σ acts like an algebraic correspondence when σ and L do.** -/
theorem ext_ΛAlg_star (g : Nat) (Alg : (Nat → Nat → R) → Prop) (hC : AlgClosed (toSemi K) (extC K g Alg))
    (hσ : Alg (matOf K (starN g))) (hL : Alg (matOf K (LN K g))) :
    AlgOp (toSemi K) (extC K g Alg) (ΛN K g) := by
  have hκ1 := hC.2 (matOf K (starN g)) (matOf K (LN K g)) hσ hL
  have hκ := hC.2 _ (matOf K (starN g)) hκ1 hσ
  refine Exists.intro _ (And.intro hκ ?_)
  intro v k hk
  have e1 : ∀ j, j < p4 g → act (toSemi K) (p4 g) (matOf K (fun w => w)) (matOf K (starN g)) v j = starN g v j :=
    fun j hj => act_matOf K (p4 g) (starN g) (star_lin K g) (star_loc g) v j hj
  have e2 : ∀ j, j < p4 g →
      act (toSemi K) (p4 g) (matOf K (fun w => w))
        (mm (toSemi K) (p4 g) (mm (toSemi K) (p4 g) (matOf K (starN g)) (matOf K (fun w => w))) (matOf K (LN K g))) v j
        = LN K g (starN g v) j := by
    intro j hj
    rw [act_comp (toSemi K) (p4 g) (p4 g) (matOf K (fun w => w)) (matOf K (fun w => w)),
      act_matOf K (p4 g) (LN K g) (lin_L K g) (L_loc K g) _ j hj]
    exact LN_loc K g _ _ e1 j hj
  show act (toSemi K) (p4 g) (matOf K (fun w => w))
      (mm (toSemi K) (p4 g) (mm (toSemi K) (p4 g)
        (mm (toSemi K) (p4 g) (mm (toSemi K) (p4 g) (matOf K (starN g)) (matOf K (fun w => w))) (matOf K (LN K g)))
        (matOf K (fun w => w))) (matOf K (starN g))) v k = ΛN K g v k
  rw [act_comp (toSemi K) (p4 g) (p4 g) (matOf K (fun w => w)) (matOf K (fun w => w)),
    act_loc K (p4 g) (matOf K (fun w => w)) (matOf K (starN g)) _ (LN K g (starN g v)) e2 k,
    act_matOf K (p4 g) (starN g) (star_lin K g) (star_loc g) _ k hk]
  exact starN_conj K g v k

/-- **B for the exterior model from algebraic id, L and σ.** -/
theorem ext_lefB_star (g : Nat) (Alg : (Nat → Nat → R) → Prop)
    (hC : AlgClosed (toSemi K) (extC K g Alg)) (hS : AlgScal (toSemi K) (extC K g Alg))
    (hI : Alg (matOf K (fun w => w))) (hL : Alg (matOf K (LN K g))) (hσ : Alg (matOf K (starN g)))
    (inv : Nat → R) (hinv : ∀ n, K.mul (inv n) (ofN K (n + 1)) = K.one) :
    LefB (toSemi K) (extC K g Alg) :=
  SCBSurjSl2.lefB_sl2 K (extC K g Alg) hC hS (ext_diag K g Alg hI) (ext_LAx K g Alg hL)
    (ΛN K g) (ext_ΛAlg_star K g Alg hC hσ hL) (wtN g) (hbd g) (lin_L K g) (lin_Λ K g) (hLw K g) (hΛw K g)
    (fun e v hv i => hcN K g e v hv i) (hΛ0 K g) (hΛ1 K g) (fun _ _ h => h) inv hinv

end

end SCBExtLam

#print axioms SCBExtLam.act_loc
#print axioms SCBExtLam.star_lin
#print axioms SCBExtLam.star_loc
#print axioms SCBExtLam.ext_ΛAlg_star
#print axioms SCBExtLam.ext_lefB_star
