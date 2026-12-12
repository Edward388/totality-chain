/-
  T127 (core, slice OP6). found/OP6 — composition for Glue lines and the
  computation rule of univalence (Orton–Pitts).
  * Composition transfers along a pointwise isomorphism of lines: if Y has
    composition and X i ≅ Y i for every i, then X has composition (compose
    the image and pull back; the result extends the partial path because the
    isomorphisms are inverse).
  * The Glue line of an isomorphism e : A ≅ B (OP5) is pointwise isomorphic
    to B (strictification), so it is a fibration over the interval whenever
    B is (fibUa).
  * uaβ: if composition in B is regular on the empty face (a constant line
    transports trivially; true in Cubical Agda's transp), then transport
    along ua e, read at the start in A and at the end in B, is e itself.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.OP5

namespace Found

namespace OP

section glueComp

variable {J : Interval} {C : Cof J}

/-- composition transfers along a pointwise isomorphism of lines -/
def compIso {X Y : J.I → Type} (E : ∀ i, TIso (X i) (Y i)) (F : Comp J C Y) : Comp J C X where
  c φ hφ u a0 hu := (E J.i1).inv (F.c φ hφ (fun i h => (E i).to (u i h)) ((E J.i0).to a0)
    (fun h => congrArg (E J.i0).to (hu h)))
  ext φ hφ u _ _ h := (congrArg (E J.i1).inv (F.ext φ hφ _ _ _ h)).trans ((E J.i1).li (u J.i1 h))

/-- fibrations transfer along a pointwise isomorphism of families -/
def fibIso {Γ : Type} {X Y : Γ → Type} (E : ∀ γ, TIso (X γ) (Y γ)) (F : Fib J C Y) : Fib J C X :=
  fun p => compIso (fun i => E (p i)) (F p)

variable (O1 : OrRec1) (S : Strict J C) {A B : Type} (e : TIso A B)

/-- the Glue line is pointwise isomorphic to B -/
def uaIso (i : J.I) : TIso (uaLine O1 S e i) B :=
  S.iso _ (cof_bd i) (fun h => (bdPart O1 e i h).1) B (fun h => (bdPart O1 e i h).2)

/-- composition on the Glue line -/
def uaComp (F : Comp J C (fun _ => B)) : Comp J C (uaLine O1 S e) := compIso (uaIso O1 S e) F

/-- the Glue line is a fibration over the interval -/
def fibUa (F : Fib J C (fun _ : J.I => B)) : Fib J C (uaLine O1 S e) := fibIso (uaIso O1 S e) F

/-- at the end of the line the glued isomorphism is the identity of B -/
theorem uaIso_1_inv (y : B) :
    (uaIso O1 S e J.i1).inv y = castT (S.eqT _ (cof_bd J.i1) (fun h => (bdPart O1 e J.i1 h).1) B
      (fun h => (bdPart O1 e J.i1 h).2) (Or.inr rfl)) (castT (congrArg Sigma.fst (bdPart_1 O1 e)).symm y) :=
  have h := (glued_iso_at O1 S e J.i1 (Or.inr rfl) (castT (congrArg Sigma.fst (bdPart_1 O1 e)).symm y)).trans
    (sig_to _ (bdPart_1 O1 e) y)
  (congrArg (uaIso O1 S e J.i1).inv h).symm.trans ((uaIso O1 S e J.i1).li _)

/-- reading the end of the Glue line in B undoes the glued isomorphism -/
theorem ua_end (y : B) : castT (ua O1 S e).tgt ((uaIso O1 S e J.i1).inv y) = y :=
  (congrArg (castT (ua O1 S e).tgt) (uaIso_1_inv O1 S e y)).trans
    ((castT_trans _ _ _).trans ((castT_trans _ _ y).trans (castT_self _ y)))

/-- reading the start of the Glue line in A, the glued isomorphism is e -/
theorem ua_start (a : A) : (uaIso O1 S e J.i0).to (castT (ua O1 S e).src.symm a) = e.to a :=
  (congrArg (uaIso O1 S e J.i0).to (castT_trans (congrArg Sigma.fst (bdPart_0 O1 e)).symm
    (S.eqT _ (cof_bd J.i0) (fun h => (bdPart O1 e J.i0 h).1) B (fun h => (bdPart O1 e J.i0 h).2) (Or.inl rfl)) a).symm).trans
    (ua_beta_iso O1 S e a)

/-- regularity of composition on the empty face -/
def Reg (F : Comp J C (fun _ => B)) : Prop :=
  ∀ u b hu, F.c (J.i0 = J.i1) (cof_empty J C) u b hu = b

/-- uaβ: transport along ua e is e -/
theorem ua_beta (F : Comp J C (fun _ => B)) (hF : Reg F)
    (u : (i : J.I) → (J.i0 = J.i1) → uaLine O1 S e i) (a : A) (hu : ∀ h, u J.i0 h = castT (ua O1 S e).src.symm a) :
    castT (ua O1 S e).tgt ((uaComp O1 S e F).c _ (cof_empty J C) u (castT (ua O1 S e).src.symm a) hu) = e.to a :=
  (congrArg (fun y => castT (ua O1 S e).tgt ((uaIso O1 S e J.i1).inv y)) (hF _ _ _)).trans
    ((ua_end O1 S e _).trans (ua_start O1 S e a))

/-- uaβ for the transport of OP3 -/
theorem ua_beta_transp (F : Comp J C (fun _ => B)) (hF : Reg F) (a : A) :
    castT (ua O1 S e).tgt (transp J C (uaComp O1 S e F) (castT (ua O1 S e).src.symm a)) = e.to a :=
  ua_beta O1 S e F hF _ a _

end glueComp

end OP

end Found

#print axioms Found.OP.compIso
#print axioms Found.OP.fibIso
#print axioms Found.OP.fibUa
#print axioms Found.OP.uaIso_1_inv
#print axioms Found.OP.ua_end
#print axioms Found.OP.ua_start
#print axioms Found.OP.ua_beta
#print axioms Found.OP.ua_beta_transp
