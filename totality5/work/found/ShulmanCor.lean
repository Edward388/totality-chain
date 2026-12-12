/-
  T136. found/ShulmanCor — Shulman (2019) as a corollary of the Orton–Pitts
  core (T127, OP1–OP7) at the value E = a Grothendieck infinity-topos (T153)
  over the classical point (excluded middle and choice as hypothesis
  variables, CP.Classical').
  A cubical type-theoretic model is the data the Orton–Pitts core takes (an
  interval with cofibrations, gluing on disjunctions, strictification, a
  universe closed under Glue codes, composition in every decoded type,
  regular on the empty face).  A presentation of an infinity-category Y by
  such a model sends codes to objects of Y, every object being equivalent
  to one in the image.  The existence of a presentation for every
  Grothendieck infinity-topos (Shulman's model-categorical theorem: type-
  theoretic model topoi) is an internal theorem of the point (out of scope).
  Inserting the value gives Shulman's conclusion:
  * Y is presentable and its defining localization is a quasi-category
    (at the classical point, T153);
  * every object of Y is, up to equivalence, a type El a of the universe;
  * the universe is univalent: every isomorphism e : El a ≅ El b gives a
    path a ~> b in U along which transport is e (OP7).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.OP7
import found.IC51

namespace Found

namespace ShulmanCor

open OP IC

/-- a cubical type-theoretic model: the data of the Orton–Pitts core -/
structure TTModel (J : Interval) (C : Cof J) where
  O : OrRec
  O1 : OrRec1
  S : Strict J C
  V : Univ J C S
  compEl : ∀ b : V.U, Comp J C (fun _ => V.El b)
  regEl : ∀ b : V.U, Reg (compEl b)

universe w

/-- a presentation of an infinity-category Y by a model -/
structure Presents {J : Interval} {C : Cof J} (Y : SSet.{w}) (M : TTModel J C) where
  ob : M.V.U → (V Y).car
  ess : ∀ y : (V Y).car, ∃ a : M.V.U, ∃ f : Mor (X := Y) (ob a) y, EquivE f

variable {J : Interval} {C : Cof J}

/-- univalence of the universe of a model, with transport -/
theorem univalent (M : TTModel J C) {a b : M.V.U} (e : TIso (M.V.El a) (M.V.El b)) :
    ∃ p : Path J M.V.U a b, ∃ Fp : Comp J C (fun i => M.V.El (p.p i)),
      ∀ x, OP.castT (congrArg M.V.El p.tgt) (transp J C Fp (OP.castT (congrArg M.V.El p.src).symm x)) = e.to x :=
  ⟨uaPath M.O M.V e, compUaU M.O M.V e (M.compEl b),
    fun x => uaU_beta M.O M.V e (M.compEl b) (M.regEl b) _ x _⟩

/-- Shulman's conclusion, from the Orton–Pitts core at a Grothendieck infinity-topos over the classical point -/
theorem shulman (Kw : ClW.{w}) (Kw' : ClW.{w + 1}) (Kc : CP.Classical')
    {κ : SSet.{w + 1} → Prop} {Y : SSet.{w + 1}} (hY : GrothTopos.{w} κ Y)
    (M : TTModel J C) (P : Presents Y M) :
    Presentable.{w} κ Y ∧
    (∃ (C' : SSet.{w + 1}) (Lc : Loc (PshS.{w} C')), κ C' ∧ LeftExact Lc.L ∧ CatEquiv Y (LocSub Lc) ∧
      Quasi (LocSub Lc)) ∧
    (∀ y : (V Y).car, ∃ a : M.V.U, ∃ f : Mor (X := Y) (P.ob a) y, EquivE f) ∧
    (∀ (a b : M.V.U) (e : TIso (M.V.El a) (M.V.El b)),
      ∃ p : Path J M.V.U a b, ∃ Fp : Comp J C (fun i => M.V.El (p.p i)),
        ∀ x, OP.castT (congrArg M.V.El p.tgt) (transp J C Fp (OP.castT (congrArg M.V.El p.src).symm x)) = e.to x) :=
  ⟨topos_presentable hY,
   match hY with
   | ⟨C', hC, Lc, _, hl, he⟩ => ⟨C', Lc, hC, hl, he, locSub_psh_quasi Kw Kw' Kc Lc⟩,
   P.ess,
   fun _ _ e => univalent M e⟩

end ShulmanCor

end Found

#print axioms Found.ShulmanCor.univalent
#print axioms Found.ShulmanCor.shulman
