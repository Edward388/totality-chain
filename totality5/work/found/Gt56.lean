/-
  T194 (classifying topos), part 56. found/Gt56 — tools for the key lemma
  of N_F: representations restrict along stages; the sieve of stages where
  e factors through a generalized element satisfying φ; for a flat F,
  finitely many pairs of arrows agreeing on e are locally equalized by one
  arrow.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt55

namespace Found

namespace Gt

open Sh

variable (T : Seq → Prop) {D : ECat.{0, 0}} (K : GTop D) (F : EFun (SynCat T) (ShCat K))

theorem rep_res {k : Nat} {c d : D.Ob} (g : D.Hom d c) {v : Nat → ((F.obj U1).1.obj c).car} {E : SObj}
    {ρ : Nat → (SynCat T).Hom E U1} {e : ((F.obj E).1.obj c).car} (r : RepAt T K F k v ρ e) :
    RepAt T K F k (fun i => (F.obj U1).1.map g (v i)) ρ ((F.obj E).1.map g e) := fun i hi =>
  ((F.obj U1).1.obj d).trans ((F.map (ρ i)).nat g e) ((F.obj U1).1.map_eqv g (r i hi))

/-- F of a composite, applied -/
theorem fcomp {A B C' : SObj} (u : (SynCat T).Hom A B) (w : (SynCat T).Hom B C') {d : D.Ob}
    (x : ((F.obj A).1.obj d).car) :
    ((F.obj C').1.obj d).eqv ((F.map ((SynCat T).comp u w)).app d x) ((F.map w).app d ((F.map u).app d x)) :=
  F.map_comp u w d x

/-- stages where e factors through a generalized element on which φ holds -/
def FacS (k : Nat) (φ : GFm) {E : SObj} (ρ : Nat → (SynCat T).Hom E U1) {c : D.Ob} (e : ((F.obj E).1.obj c).car) :
    Sieve D c where
  S := fun {d} g => ∃ (E' : SObj) (w : (SynCat T).Hom E' E) (e' : ((F.obj E').1.obj d).car),
    ((F.obj E).1.obj d).eqv ((F.map w).app d e') ((F.obj E).1.map g e) ∧ Sem T k E' (fun i => (SynCat T).comp w (ρ i)) φ
  resp := fun h ⟨E', w, e', h1, hs⟩ => ⟨E', w, e', ((F.obj E).1.obj _).trans h1 ((F.obj E).1.map_resp e h), hs⟩
  stable := fun {_ _} {g} ⟨E', w, e', h1, hs⟩ h => ⟨E', w, (F.obj E').1.map h e',
    ((F.obj E).1.obj _).trans ((F.map w).nat h e') (((F.obj E).1.obj _).trans ((F.obj E).1.map_eqv h h1)
      (((F.obj E).1.obj _).symm ((F.obj E).1.map_comp h g e))), hs⟩

/-- stages where e factors through an arrow equalizing the listed pairs -/
def EqzL (ps : List (Nat × Nat)) {E : SObj} (a b : Nat → (SynCat T).Hom E U1) {c : D.Ob}
    (e : ((F.obj E).1.obj c).car) : Sieve D c where
  S := fun {d} g => ∃ (E' : SObj) (w : (SynCat T).Hom E' E) (e' : ((F.obj E').1.obj d).car),
    ((F.obj E).1.obj d).eqv ((F.map w).app d e') ((F.obj E).1.map g e) ∧
    ∀ p, p ∈ ps → (SynCat T).heq ((SynCat T).comp w (a p.1)) ((SynCat T).comp w (b p.2))
  resp := fun h ⟨E', w, e', h1, hs⟩ => ⟨E', w, e', ((F.obj E).1.obj _).trans h1 ((F.obj E).1.map_resp e h), hs⟩
  stable := fun {_ _} {g} ⟨E', w, e', h1, hs⟩ h => ⟨E', w, (F.obj E').1.map h e',
    ((F.obj E).1.obj _).trans ((F.map w).nat h e') (((F.obj E).1.obj _).trans ((F.obj E).1.map_eqv h h1)
      (((F.obj E).1.obj _).symm ((F.obj E).1.map_comp h g e))), hs⟩

theorem eqz_pairs (hF : FlatF K F) : (ps : List (Nat × Nat)) → ∀ {E : SObj} (a b : Nat → (SynCat T).Hom E U1)
    {c : D.Ob} (e : ((F.obj E).1.obj c).car),
    (∀ p, p ∈ ps → ((F.obj U1).1.obj c).eqv ((F.map (a p.1)).app c e) ((F.map (b p.2)).app c e)) →
    K.cov (EqzL T K F ps a b e)
  | [], E, _, _, c, e, _ => cov_mono K (K.top c) (fun d g _ =>
      ⟨E, (SynCat T).id E, (F.obj E).1.map g e, F.map_id E d _, fun _ m => nomatch m⟩)
  | p :: ps, E, a, b, c, e, h => by
    let C := SynCat T
    let PU := (F.obj U1).1
    refine K.trans (hF.eqz (a p.1) (b p.2) e (h p (.head _))) (fun d g ⟨E1, w1, e1, hw1, h1⟩ => ?_)
    have h' : ∀ q, q ∈ ps → (PU.obj d).eqv ((F.map (C.comp w1 (a q.1))).app d e1) ((F.map (C.comp w1 (b q.2))).app d e1) :=
      fun q hq => (PU.obj d).trans (fcomp T K F w1 (a q.1) e1) ((PU.obj d).trans
        ((F.map (a q.1)).app_eqv d h1) ((PU.obj d).trans ((F.map (a q.1)).nat g e) ((PU.obj d).trans
          (PU.map_eqv g (h q (.tail _ hq))) ((PU.obj d).trans ((PU.obj d).symm ((F.map (b q.2)).nat g e))
            ((PU.obj d).trans ((F.map (b q.2)).app_eqv d (((F.obj E).1.obj d).symm h1))
              ((PU.obj d).symm (fcomp T K F w1 (b q.2) e1)))))))
    refine cov_mono K (eqz_pairs hF ps (fun i => C.comp w1 (a i)) (fun i => C.comp w1 (b i)) e1 h')
      (fun d' g' ⟨E2, w2, e2, hw2, h2⟩ => ⟨E2, C.comp w2 w1, e2, ?_, fun q hq => ?_⟩)
    · exact ((F.obj E).1.obj d').trans (fcomp T K F w2 w1 e2) (((F.obj E).1.obj d').trans
        ((F.map w1).app_eqv d' hw2) (((F.obj E).1.obj d').trans ((F.map w1).nat g' e1) (((F.obj E).1.obj d').trans
          ((F.obj E).1.map_eqv g' h1) (((F.obj E).1.obj d').symm ((F.obj E).1.map_comp g' g e)))))
    · cases hq with
      | head => exact C.htrans (C.assoc w2 w1 (a p.1)) (C.htrans (C.comp_resp (C.hrefl w2) hw1)
          (C.hsymm (C.assoc w2 w1 (b p.2))))
      | tail _ hq' => exact C.htrans (C.assoc w2 w1 (a q.1)) (C.htrans (h2 q hq')
          (C.hsymm (C.assoc w2 w1 (b q.2))))

end Gt

end Found

#print axioms Found.Gt.rep_res
#print axioms Found.Gt.FacS
#print axioms Found.Gt.eqz_pairs
#print axioms Found.Gt.fcomp
