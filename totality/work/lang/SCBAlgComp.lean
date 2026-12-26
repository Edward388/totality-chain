/-
  lang/SCBAlgComp — SC_MAP step S11-B6 tool (operators built from algebraic ones). In correspondence data C (lang/SCBDef)
  with algebraic matrices closed under composition (AlgClosed), if f and g act like algebraic correspondences (AlgOp) and
  g only reads its input below n (Loc), then g ∘ f acts like the algebraic correspondence (κ_f P) κ_g:
      AlgOp f, AlgOp g, Loc n g  ⇒  AlgOp (g ∘ f)                                            (algOp_comp)
  and three-fold composites (algOp_comp3). This is the form needed for the Fourier route to Λ on an abelian variety,
  Λ = F^(−1) ∘ L̂ ∘ F with F, F^(−1), L̂ algebraic (Beauville, Künnemann): the combinatorial star σ of lang/SCBExtStar
  sends x_i to y_i on H^1 and is not expected to be algebraic, so lang/SCBExtLam is to be used with F in place of σ.
    act_loc, algOp_comp, algOp_comp3
  Lean 4 core plus lang/SCBLinMat; proofs by hand, no axioms.
-/
import lang.SCBLinMat

namespace SCBAlgComp

open DetChain LibRing LibSum SCBDef SCBLag SCBLinMat SCKun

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

/-- **composites of algebraic operators are algebraic.** -/
theorem algOp_comp (C : CorrData R) (hC : AlgClosed (toSemi K) C) (f g : (Nat → R) → Nat → R)
    (hf : AlgOp (toSemi K) C f) (hg : AlgOp (toSemi K) C g) :
    AlgOp (toSemi K) C (fun v => g (f v)) :=
  match hf, hg with
  | Exists.intro κf (And.intro af ef), Exists.intro κg (And.intro ag eg) =>
    Exists.intro (mm (toSemi K) C.n (mm (toSemi K) C.n κf C.P) κg) (And.intro (hC.2 κf κg af ag) (fun v k hk => by
      rw [act_comp (toSemi K) C.n C.n C.P C.P κf κg v k,
        act_loc K C.n C.P κg (act (toSemi K) C.n C.P κf v) (f v) (fun j hj => ef v j hj) k]
      exact eg (f v) k hk))

/-- **three-fold composites (the Fourier conjugate F' ∘ L' ∘ F).** -/
theorem algOp_comp3 (C : CorrData R) (hC : AlgClosed (toSemi K) C) (f g h : (Nat → R) → Nat → R)
    (hf : AlgOp (toSemi K) C f) (hg : AlgOp (toSemi K) C g) (hh : AlgOp (toSemi K) C h) :
    AlgOp (toSemi K) C (fun v => h (g (f v))) :=
  algOp_comp K C hC (fun v => g (f v)) h (algOp_comp K C hC f g hf hg) hh

end

end SCBAlgComp

#print axioms SCBAlgComp.act_loc
#print axioms SCBAlgComp.algOp_comp
#print axioms SCBAlgComp.algOp_comp3
