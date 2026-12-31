/-
  T194 (classifying topos), part 57. found/Gt57 — the key lemma for N_F,
  first cases: for a representation e of the values v (through ρ),
  N_F forces φ at v iff, locally, e factors through a generalized element
  on which φ holds. Cases ⊤, equality and conjunction (flatness).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt56

namespace Found

namespace Gt

open Sh

variable (T : Seq → Prop) {D : ECat.{0, 0}} (K : GTop D) (F : EFun (SynCat T) (ShCat K))

/-- the key lemma's statement for φ in k variables -/
def KLst (φ : GFm) (k : Nat) : Prop :=
  ∀ (c : D.Ob) (v : Nat → ((F.obj U1).1.obj c).car) (E : SObj) (ρ : Nat → (SynCat T).Hom E U1)
    (e : ((F.obj E).1.obj c).car), RepAt T K F k v ρ e →
    (force K (NFStr T K F) c v φ ↔ K.cov (FacS T K F k φ ρ e))

/-- chaining two factorizations -/
theorem fac_comp {E E1 E3 : SObj} (w1 : (SynCat T).Hom E1 E) (u : (SynCat T).Hom E3 E1) {c d d' : D.Ob}
    (g : D.Hom d c) (g' : D.Hom d' d) {e : ((F.obj E).1.obj c).car} {e1 : ((F.obj E1).1.obj d).car}
    {e3 : ((F.obj E3).1.obj d').car} (h1 : ((F.obj E).1.obj d).eqv ((F.map w1).app d e1) ((F.obj E).1.map g e))
    (h3 : ((F.obj E1).1.obj d').eqv ((F.map u).app d' e3) ((F.obj E1).1.map g' e1)) :
    ((F.obj E).1.obj d').eqv ((F.map ((SynCat T).comp u w1)).app d' e3) ((F.obj E).1.map (D.comp g' g) e) :=
  ((F.obj E).1.obj d').trans (fcomp T K F u w1 e3) (((F.obj E).1.obj d').trans ((F.map w1).app_eqv d' h3)
    (((F.obj E).1.obj d').trans ((F.map w1).nat g' e1) (((F.obj E).1.obj d').trans ((F.obj E).1.map_eqv g' h1)
      (((F.obj E).1.obj d').symm ((F.obj E).1.map_comp g' g e)))))

theorem kl_top (k : Nat) : KLst T K F .top k := fun c _ E _ e _ =>
  ⟨fun _ => cov_mono K (K.top c) (fun d g _ => ⟨E, (SynCat T).id E, (F.obj E).1.map g e, F.map_id E d _,
    fun _ _ _ _ _ _ => trivial⟩), fun _ => trivial⟩

/-- equal arrows give Sem of an equality -/
theorem sem_eq_of_heq {k i j : Nat} (hi : i < k) (hj : j < k) {E : SObj} (ρ : Nat → (SynCat T).Hom E U1)
    (h : ArrEq T U1 (ρ i).1 (ρ j).1) : Sem T k E ρ (.eq i j) := fun N c σ v _ hv =>
  (ρ j).2.2.2.2 N c σ [v i] [v j] rfl rfl ((h N c σ [v i] rfl).1 (hv i hi)) (hv j hj) 0 Nat.zero_lt_one

/-- Sem of an equality makes the arrows equal -/
theorem heq_of_sem_eq {k i j : Nat} (hi : i < k) (hj : j < k) {E : SObj} (ρ : Nat → (SynCat T).Hom E U1)
    (h : Sem T k E ρ (.eq i j)) : ArrEq T U1 (ρ i).1 (ρ j).1 := fun N _ σ ys hl =>
  match ys, hl with
  | [y], _ =>
    have h' : Sem T k E ρ (.eq j i) := fun N c σ v hφ hv => (N.M.P.obj c).symm (h N c σ v hφ hv)
    ⟨tl_eq_dir T k i j hi hj E ρ h N σ y, tl_eq_dir T k j i hj hi E ρ h' N σ y⟩
  | [], hl => Nat.noConfusion hl
  | _ :: _ :: _, hl => Nat.noConfusion (Nat.succ.inj hl)

theorem kl_eq (hF : FlatF K F) (k i j : Nat) (hi : i < k) (hj : j < k) : KLst T K F (.eq i j) k := by
  intro c v E ρ e r
  let PU := (F.obj U1).1
  constructor
  · intro h
    have he : (PU.obj c).eqv ((F.map (ρ i)).app c e) ((F.map (ρ j)).app c e) :=
      (PU.obj c).trans (r i hi) ((PU.obj c).trans h ((PU.obj c).symm (r j hj)))
    exact cov_mono K (hF.eqz (ρ i) (ρ j) e he) (fun _ _ ⟨E', w, z, hw, hz⟩ =>
      ⟨E', w, z, hz, sem_eq_of_heq T hi hj _ (fun N c σ ys hl =>
        ((SynCat T).htrans ((SynCat T).htrans (show (SynCat T).heq ((SynCat T).comp w (ρ i)) ((SynCat T).comp w (ρ i))
          from (SynCat T).hrefl _) hw) ((SynCat T).hrefl _)) N c σ ys hl)⟩)
  · intro h
    refine (nf_closed T K F).sep c _ h (v i) (v j) (fun d g ⟨E', w, e', h1, hs⟩ => ?_)
    have ae := heq_of_sem_eq T hi hj _ hs
    have q : (PU.obj d).eqv ((F.map ((SynCat T).comp w (ρ i))).app d e') ((F.map ((SynCat T).comp w (ρ j))).app d e') :=
      F.map_resp (a := E') (b := U1) (f := (SynCat T).comp w (ρ i)) (g := (SynCat T).comp w (ρ j)) ae d e'
    have qi : (PU.obj d).eqv ((F.map ((SynCat T).comp w (ρ i))).app d e') (PU.map g (v i)) :=
      (PU.obj d).trans (fcomp T K F w (ρ i) e') ((PU.obj d).trans ((F.map (ρ i)).app_eqv d h1)
        ((PU.obj d).trans ((F.map (ρ i)).nat g e) (PU.map_eqv g (r i hi))))
    have qj : (PU.obj d).eqv ((F.map ((SynCat T).comp w (ρ j))).app d e') (PU.map g (v j)) :=
      (PU.obj d).trans (fcomp T K F w (ρ j) e') ((PU.obj d).trans ((F.map (ρ j)).app_eqv d h1)
        ((PU.obj d).trans ((F.map (ρ j)).nat g e) (PU.map_eqv g (r j hj))))
    exact (PU.obj d).trans ((PU.obj d).symm qi) ((PU.obj d).trans q qj)

/-- two factorizations of e have a common refinement -/
theorem fac_meet (hF : FlatF K F) (k : Nat) {a b : GFm} {E : SObj} (ρ : Nat → (SynCat T).Hom E U1)
    {c : D.Ob} (e : ((F.obj E).1.obj c).car) (ha : K.cov (FacS T K F k a ρ e)) (hb : K.cov (FacS T K F k b ρ e)) :
    K.cov (FacS T K F k (.conj a b) ρ e) := by
  let C := SynCat T
  refine K.trans (cov_meet K ha hb) (fun d g ⟨⟨E1, w1, e1, h1, s1⟩, ⟨E2, w2, e2, h2, s2⟩⟩ => ?_)
  refine K.trans (hF.pair e1 e2) (fun d' g' ⟨E3, u1, u2, e3, k1, k2⟩ => ?_)
  have f1 := fac_comp T K F w1 u1 g g' h1 k1
  have f2 := fac_comp T K F w2 u2 g g' h2 k2
  refine cov_mono K (hF.eqz (C.comp u1 w1) (C.comp u2 w2) e3 (((F.obj E).1.obj d').trans f1 (((F.obj E).1.obj d').symm f2)))
    (fun d'' g'' ⟨E4, w4, e4, hw4, k4⟩ => ⟨E4, C.comp w4 (C.comp u1 w1), e4, ?_, ?_⟩)
  · have q := ((F.obj E).1.obj d'').trans (fcomp T K F w4 (C.comp u1 w1) e4) (((F.obj E).1.obj d'').trans
      ((F.map (C.comp u1 w1)).app_eqv d'' k4) (((F.obj E).1.obj d'').trans ((F.map (C.comp u1 w1)).nat g'' e3)
        (((F.obj E).1.obj d'').trans ((F.obj E).1.map_eqv g'' f1)
          (((F.obj E).1.obj d'').symm ((F.obj E).1.map_comp g'' (D.comp g' g) e)))))
    exact ((F.obj E).1.obj d'').trans q ((F.obj E).1.map_resp e (D.hsymm (D.assoc g'' g' g)))
  · have sa : Sem T k E4 (fun i => C.comp (C.comp w4 u1) (C.comp w1 (ρ i))) a := sem_pre T (C.comp w4 u1) _ s1
    have sb : Sem T k E4 (fun i => C.comp (C.comp w4 u2) (C.comp w2 (ρ i))) b := sem_pre T (C.comp w4 u2) _ s2
    refine fun N c σ v hE hv => ⟨sa N c σ v hE (fun i hi => ?_), sb N c σ v hE (fun i hi => ?_)⟩
    · exact (C.htrans (C.assoc w4 (C.comp u1 w1) (ρ i)) (C.htrans (C.comp_resp (C.hrefl w4) (C.assoc u1 w1 (ρ i)))
        (C.hsymm (C.assoc w4 u1 (C.comp w1 (ρ i)))))
        N c σ [v i] rfl).1 (hv i hi)
    · exact (C.htrans (C.comp_resp hw4 (C.hrefl (ρ i))) (C.htrans (C.assoc w4 (C.comp u2 w2) (ρ i))
        (C.htrans (C.comp_resp (C.hrefl w4) (C.assoc u2 w2 (ρ i)))
          (C.hsymm (C.assoc w4 u2 (C.comp w2 (ρ i))))))
        N c σ [v i] rfl).1 (hv i hi)

theorem kl_conj (hF : FlatF K F) (k : Nat) (a b : GFm) (ha : KLst T K F a k) (hb : KLst T K F b k) :
    KLst T K F (.conj a b) k := fun c v E ρ e r =>
  ⟨fun ⟨h1, h2⟩ => fac_meet T K F hF k ρ e ((ha c v E ρ e r).1 h1) ((hb c v E ρ e r).1 h2),
   fun h => ⟨(ha c v E ρ e r).2 (cov_mono K h (fun _ _ ⟨E', w, e', h1, s⟩ =>
      ⟨E', w, e', h1, fun N c σ v hE hv => (s N c σ v hE hv).1⟩)),
    (hb c v E ρ e r).2 (cov_mono K h (fun _ _ ⟨E', w, e', h1, s⟩ =>
      ⟨E', w, e', h1, fun N c σ v hE hv => (s N c σ v hE hv).2⟩))⟩⟩

end Gt

end Found

#print axioms Found.Gt.fac_comp
#print axioms Found.Gt.kl_top
#print axioms Found.Gt.heq_of_sem_eq
#print axioms Found.Gt.kl_eq
#print axioms Found.Gt.fac_meet
#print axioms Found.Gt.kl_conj
#print axioms Found.Gt.sem_eq_of_heq
