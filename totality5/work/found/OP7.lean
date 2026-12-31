/-
  T127 (core, slice OP7). found/OP7 — a univalent universe (Orton–Pitts).
  A universe is a type of codes U with decoding El, closed under Glue codes
  (the code of a Glue type decodes to the strictified type of OP5 and agrees
  on its face with the partial code).  The universe itself is data (a
  hypothesis structure, as in Licata–Orton–Pitts–Spitters where its
  construction needs a tiny interval), never a Lean axiom.  Then:
  * every isomorphism e : El a ≅ El b gives a path a ~> b in U (uaPath),
  * the decoded line along it is a fibration whenever El b is (fibUaU),
  * uaβ: transport along the decoded line, read at the start in El a and at
    the end in El b, is e (given regular composition on the empty face).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.OP6

namespace Found

namespace OP

/-- composition of isomorphisms -/
def TIso.comp {X Y Z : Type} (e1 : TIso X Y) (e2 : TIso Y Z) : TIso X Z :=
  ⟨fun x => e2.to (e1.to x), fun z => e1.inv (e2.inv z),
   fun x => (congrArg e1.inv (e2.li (e1.to x))).trans (e1.li x),
   fun z => (congrArg e2.to (e1.ri (e2.inv z))).trans (e2.ri z)⟩

/-- the isomorphism given by an equality of types -/
def castIso {X Y : Type} (h : X = Y) : TIso X Y :=
  ⟨castT h, castT h.symm, castT_back h, castT_back h.symm⟩

/-- a universe closed under Glue codes -/
structure Univ (J : Interval) (C : Cof J) (S : Strict J C) where
  U : Type
  El : U → Type
  code : (φ : Prop) → C.isCof φ → (T : φ → U) → (b : U) → ((h : φ) → TIso (El (T h)) (El b)) → U
  el_code : ∀ φ hφ T b f, El (code φ hφ T b f) = S.G φ hφ (fun h => El (T h)) (El b) f
  code_on : ∀ φ hφ T b f (h : φ), code φ hφ T b f = T h

section univ

variable {J : Interval} {C : Cof J} {S : Strict J C} (O : OrRec) (V : Univ J C S)
  {a b : V.U} (e : TIso (V.El a) (V.El b))

theorem sigU_to {b : V.U} {x : V.U} {e : TIso (V.El x) (V.El b)} (p : (X : V.U) × TIso (V.El X) (V.El b))
    (hp : p = ⟨x, e⟩) (y : V.El x) :
    p.2.to (castT (congrArg (fun q : (X : V.U) × TIso (V.El X) (V.El b) => V.El q.1) hp).symm y) = e.to y := by
  cases hp; rfl

/-- the partial code on the boundary: (a, e) at 0, (b, id) at 1 -/
def bdU (i : J.I) : bd J i → (X : V.U) × TIso (V.El X) (V.El b) :=
  O.glue (fun _ => ⟨a, e⟩) (fun _ => ⟨b, TIso.refl _⟩) (fun e0 e1 => absurd (e0.symm.trans e1) J.ne)

theorem bdU_0 : bdU O V e J.i0 (Or.inl rfl) = ⟨a, e⟩ := O.glue_l _ _ _ rfl

theorem bdU_1 : bdU O V e J.i1 (Or.inr rfl) = ⟨b, TIso.refl _⟩ := O.glue_r _ _ _ rfl

/-- the Glue code line -/
def uaU (i : J.I) : V.U :=
  V.code (bd J i) (cof_bd i) (fun h => (bdU O V e i h).1) b (fun h => (bdU O V e i h).2)

theorem uaU_0 : uaU O V e J.i0 = a :=
  (V.code_on _ _ _ _ _ (Or.inl rfl)).trans (congrArg Sigma.fst (bdU_0 O V e))

theorem uaU_1 : uaU O V e J.i1 = b :=
  (V.code_on _ _ _ _ _ (Or.inr rfl)).trans (congrArg Sigma.fst (bdU_1 O V e))

/-- univalence: a path in the universe from an isomorphism -/
def uaPath : Path J V.U a b := ⟨uaU O V e, uaU_0 O V e, uaU_1 O V e⟩

/-- the decoded line is pointwise isomorphic to El b -/
def elIso (i : J.I) : TIso (V.El (uaU O V e i)) (V.El b) :=
  TIso.comp (castIso (V.el_code _ (cof_bd i) _ b _))
    (S.iso _ (cof_bd i) (fun h => V.El (bdU O V e i h).1) (V.El b) (fun h => (bdU O V e i h).2))

/-- the decoded line is a fibration whenever El b is -/
def fibUaU (F : Fib J C (fun _ : J.I => V.El b)) : Fib J C (fun i => V.El (uaU O V e i)) :=
  fibIso (elIso O V e) F

/-- composition on the decoded line -/
def compUaU (F : Comp J C (fun _ => V.El b)) : Comp J C (fun i => V.El (uaU O V e i)) :=
  compIso (elIso O V e) F

/-- at the start the glued isomorphism is e -/
theorem elIso_start (x : V.El a) :
    (elIso O V e J.i0).to (castT (congrArg V.El (uaU_0 O V e)).symm x) = e.to x :=
  let q := congrArg (fun p : (X : V.U) × TIso (V.El X) (V.El b) => V.El p.1) (bdU_0 O V e)
  have A := (castT_trans (congrArg V.El (uaU_0 O V e)).symm
    (V.el_code _ (cof_bd J.i0) (fun h => (bdU O V e J.i0 h).1) b (fun h => (bdU O V e J.i0 h).2)) x).trans
    (castT_trans q.symm (S.eqT _ (cof_bd J.i0) (fun h => V.El (bdU O V e J.i0 h).1) (V.El b)
      (fun h => (bdU O V e J.i0 h).2) (Or.inl rfl)) x).symm
  (congrArg (S.iso _ (cof_bd J.i0) (fun h => V.El (bdU O V e J.i0 h).1) (V.El b)
      (fun h => (bdU O V e J.i0 h).2)).to A).trans
    ((S.iso_ext _ (cof_bd J.i0) (fun h => V.El (bdU O V e J.i0 h).1) (V.El b)
      (fun h => (bdU O V e J.i0 h).2) (Or.inl rfl) _).trans (sigU_to V _ (bdU_0 O V e) x))

/-- at the end the glued isomorphism is the identity -/
theorem elIso_end (y : V.El b) :
    castT (congrArg V.El (uaU_1 O V e)) ((elIso O V e J.i1).inv y) = y :=
  let q := congrArg (fun p : (X : V.U) × TIso (V.El X) (V.El b) => V.El p.1) (bdU_1 O V e)
  let E := S.eqT _ (cof_bd J.i1) (fun h => V.El (bdU O V e J.i1 h).1) (V.El b)
      (fun h => (bdU O V e J.i1 h).2) (Or.inr rfl)
  let I := S.iso _ (cof_bd J.i1) (fun h => V.El (bdU O V e J.i1 h).1) (V.El b) (fun h => (bdU O V e J.i1 h).2)
  have h1 : I.to (castT E (castT q.symm y)) = y :=
    (S.iso_ext _ (cof_bd J.i1) (fun h => V.El (bdU O V e J.i1 h).1) (V.El b)
      (fun h => (bdU O V e J.i1 h).2) (Or.inr rfl) _).trans (sigU_to V _ (bdU_1 O V e) y)
  have h2 : I.inv y = castT E (castT q.symm y) := (congrArg I.inv h1).symm.trans (I.li _)
  (congrArg (fun z => castT (congrArg V.El (uaU_1 O V e))
      (castT (V.el_code _ (cof_bd J.i1) (fun h => (bdU O V e J.i1 h).1) b (fun h => (bdU O V e J.i1 h).2)).symm z)) h2).trans
    ((congrArg (castT (congrArg V.El (uaU_1 O V e))) ((castT_trans _ _ _).trans (castT_trans _ _ _))).trans
      ((castT_trans _ _ _).trans (castT_self _ y)))

/-- uaβ in the universe: transport along the decoded line of ua e is e -/
theorem uaU_beta (F : Comp J C (fun _ => V.El b)) (hF : Reg F)
    (u : (i : J.I) → (J.i0 = J.i1) → V.El (uaU O V e i)) (x : V.El a)
    (hu : ∀ h, u J.i0 h = castT (congrArg V.El (uaU_0 O V e)).symm x) :
    castT (congrArg V.El (uaU_1 O V e))
      ((compUaU O V e F).c _ (cof_empty J C) u (castT (congrArg V.El (uaU_0 O V e)).symm x) hu) = e.to x :=
  (congrArg (fun y => castT (congrArg V.El (uaU_1 O V e)) ((elIso O V e J.i1).inv y)) (hF _ _ _)).trans
    ((elIso_end O V e _).trans (elIso_start O V e x))

end univ

end OP

end Found

#print axioms Found.OP.TIso.comp
#print axioms Found.OP.castIso
#print axioms Found.OP.sigU_to
#print axioms Found.OP.uaU_0
#print axioms Found.OP.uaU_1
#print axioms Found.OP.uaPath
#print axioms Found.OP.fibUaU
#print axioms Found.OP.elIso_start
#print axioms Found.OP.elIso_end
#print axioms Found.OP.uaU_beta
#print axioms Found.OP.bdU_0
#print axioms Found.OP.bdU_1
