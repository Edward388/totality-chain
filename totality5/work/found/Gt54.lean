/-
  T194 (classifying topos), part 54. found/Gt54 — Sem along arrows:
  precomposition with u : E' → E preserves Sem, equal element-arrows can be
  exchanged, a disjunct gives the disjunction; list equivalence tools.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt53

namespace Found

namespace Gt

open Sh

variable (T : Seq → Prop)

theorem sem_pre {k : Nat} {E E' : SObj} (u : (SynCat T).Hom E' E) (ρ : Nat → (SynCat T).Hom E U1) {φ : GFm}
    (h : Sem T k E ρ φ) : Sem T k E' (fun i => (SynCat T).comp u (ρ i)) φ := by
  intro N c σ v hE hv
  refine force_local N.K N.M N.closed φ v _ (exN_wit N.K N.M _ E.n σ (u.2.2.2.1 N c σ hE)) (fun d g ⟨ys, hyl, fu⟩ => ?_)
  have hE2 := (u.2.2.1 N d (resV N.M g σ) ys hyl fu).2
  refine h N d (extLV N.M (resV N.M g σ) ys) (resV N.M g v) hE2 (fun i hi => ?_)
  have h1 := force_resp N.K N.M _ (ext_res N.M g σ (v i)) (force_stable N.K N.M _ g _ (hv i hi))
  exact comp_elim T u.2 (ρ i).2 N (resV N.M g σ) ys [_] hyl rfl h1 fu

theorem sem_heq {k : Nat} {E : SObj} {ρ ρ' : Nat → (SynCat T).Hom E U1} {φ : GFm}
    (he : ∀ i, i < k → ArrEq T U1 (ρ i).1 (ρ' i).1) (h : Sem T k E ρ φ) : Sem T k E ρ' φ :=
  fun N c σ v hE hv => h N c σ v hE (fun i hi => (he i hi N c σ [v i] rfl).2 (hv i hi))

theorem sem_sup {k : Nat} {E : SObj} {ρ : Nat → (SynCat T).Hom E U1} {φs : Nat → GFm} (n : Nat)
    (h : Sem T k E ρ (φs n)) : Sem T k E ρ (.sup φs) :=
  fun N c σ v hE hv => ⟨maxS c, N.K.top c, fun _ g _ => ⟨n, force_stable N.K N.M _ g _ (h N c σ v hE hv)⟩⟩

section L

variable {C : ECat.{0, 0}} (P : Psh.{0, 0, 0} C)

theorem leq_refl {c : C.Ob} : (l : List (P.obj c).car) → LEq P c l l
  | [] => trivial
  | _ :: l => ⟨(P.obj c).refl _, leq_refl l⟩

theorem leq_symm {c : C.Ob} : (l l' : List (P.obj c).car) → LEq P c l l' → LEq P c l' l
  | [], [], _ => trivial
  | _ :: l, _ :: l', ⟨h1, h2⟩ => ⟨(P.obj c).symm h1, leq_symm l l' h2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem leq_trans {c : C.Ob} : (l l' l'' : List (P.obj c).car) → LEq P c l l' → LEq P c l' l'' → LEq P c l l''
  | [], [], [], _, _ => trivial
  | _ :: l, _ :: l', _ :: l'', ⟨h1, h2⟩, ⟨k1, k2⟩ => ⟨(P.obj c).trans h1 k1, leq_trans l l' l'' h2 k2⟩
  | [], [], _ :: _, _, h => h.elim
  | [], _ :: _, _, h, _ => h.elim
  | _ :: _, [], _, h, _ => h.elim
  | _ :: _, _ :: _, [], _, h => h.elim

theorem leq_lmap {c d : C.Ob} (f : C.Hom d c) : (l l' : List (P.obj c).car) → LEq P c l l' →
    LEq P d (lmapG (P.map f) l) (lmapG (P.map f) l')
  | [], [], _ => trivial
  | _ :: l, _ :: l', ⟨h1, h2⟩ => ⟨P.map_eqv f h1, leq_lmap f l l' h2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem leq_comp {c d e : C.Ob} (f : C.Hom d c) (g : C.Hom e d) : (l : List (P.obj c).car) →
    LEq P e (lmapG (P.map g) (lmapG (P.map f) l)) (lmapG (P.map (C.comp g f)) l)
  | [] => trivial
  | _ :: l => ⟨(P.obj e).symm (P.map_comp g f _), leq_comp f g l⟩

theorem leq_resp {c d : C.Ob} {f f' : C.Hom d c} (h : C.heq f f') : (l : List (P.obj c).car) →
    LEq P d (lmapG (P.map f) l) (lmapG (P.map f') l)
  | [] => trivial
  | _ :: l => ⟨P.map_resp _ h, leq_resp h l⟩

theorem leq_len {c : C.Ob} : (l l' : List (P.obj c).car) → LEq P c l l' → lenG l = lenG l'
  | [], [], _ => rfl
  | _ :: l, _ :: l', ⟨_, h2⟩ => congrArg (· + 1) (leq_len l l' h2)
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

end L

end Gt

end Found

#print axioms Found.Gt.sem_pre
#print axioms Found.Gt.sem_heq
#print axioms Found.Gt.sem_sup
#print axioms Found.Gt.leq_trans
#print axioms Found.Gt.leq_comp
#print axioms Found.Gt.leq_len
#print axioms Found.Gt.leq_refl
#print axioms Found.Gt.leq_symm
#print axioms Found.Gt.leq_lmap
#print axioms Found.Gt.leq_resp
