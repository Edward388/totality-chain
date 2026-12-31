/-
  T194 (classifying topos), part 58. found/Gt58 — reindexing lists for the
  atomic case: revIdx l j is the j-th entry of l counted from the end, so
  mapping over rangeG (length l) through revIdx is mapping over l; list
  equivalence and membership.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt57

namespace Found

namespace Gt

open Sh

def pickR (n a r j : Nat) : Nat :=
  match Nat.decEq j n with
  | isTrue _ => a
  | isFalse _ => r

def revIdx : List Nat → Nat → Nat
  | [], _ => 0
  | a :: l, j => pickR (lenG l) a (revIdx l j) j

theorem revIdx_top (a : Nat) (l : List Nat) : revIdx (a :: l) (lenG l) = a := by
  show pickR (lenG l) a (revIdx l (lenG l)) (lenG l) = a
  unfold pickR
  match Nat.decEq (lenG l) (lenG l) with
  | isTrue _ => rfl
  | isFalse h => exact absurd rfl h

theorem revIdx_ne (a : Nat) (l : List Nat) {j : Nat} (h : j ≠ lenG l) : revIdx (a :: l) j = revIdx l j := by
  show pickR (lenG l) a (revIdx l j) j = revIdx l j
  unfold pickR
  match Nat.decEq j (lenG l) with
  | isTrue e => exact absurd e h
  | isFalse _ => rfl

theorem lmapG_congr {X Y : Type} {f g : X → Y} : (l : List X) → (∀ x, x ∈ l → f x = g x) → lmapG f l = lmapG g l
  | [], _ => rfl
  | x :: l, h => by
    show f x :: lmapG f l = g x :: lmapG g l
    rw [h x (.head _), lmapG_congr l (fun y hy => h y (.tail _ hy))]

theorem rev_lmap {Y : Type} (f : Nat → Y) : (l : List Nat) →
    lmapG (fun j => f (revIdx l j)) (rangeG (lenG l)) = lmapG f l
  | [] => rfl
  | a :: l => by
    show f (revIdx (a :: l) (lenG l)) :: lmapG (fun j => f (revIdx (a :: l) j)) (rangeG (lenG l)) = f a :: lmapG f l
    rw [revIdx_top, lmapG_congr (f := fun j => f (revIdx (a :: l) j)) (g := fun j => f (revIdx l j)) _
      (fun j hj => by rw [revIdx_ne a l (Nat.ne_of_lt (mem_rangeG _ j hj))]), rev_lmap f l]

theorem revIdx_mem : (l : List Nat) → ∀ j, j < lenG l → revIdx l j ∈ l
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | a :: l, j, h => match Nat.decEq j (lenG l) with
    | isTrue e => by rw [e, revIdx_top]; exact .head _
    | isFalse ne => by
      rw [revIdx_ne a l ne]
      exact .tail _ (revIdx_mem l j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) ne))

theorem allLt_mem {k : Nat} : (l : List Nat) → AllLtG k l → ∀ x, x ∈ l → x < k
  | _ :: _, h, _, .head _ => h.1
  | _ :: l, h, x, .tail _ m => allLt_mem l h.2 x m

theorem lmap_lmap {X Y Z : Type} (f : X → Y) (g : Y → Z) : (l : List X) →
    lmapG g (lmapG f l) = lmapG (fun x => g (f x)) l
  | [] => rfl
  | x :: l => by show g (f x) :: lmapG g (lmapG f l) = g (f x) :: _; rw [lmap_lmap f g l]

section L

variable {C : ECat.{0, 0}} (P : Psh.{0, 0, 0} C)

theorem leq_mem {X : Type} {c : C.Ob} (f f' : X → (P.obj c).car) : (l : List X) →
    LEq P c (lmapG f l) (lmapG f' l) → ∀ x, x ∈ l → (P.obj c).eqv (f x) (f' x)
  | _ :: _, h, _, .head _ => h.1
  | _ :: l, h, x, .tail _ m => leq_mem f f' l h.2 x m

theorem leq_of_mem {X : Type} {c : C.Ob} (f f' : X → (P.obj c).car) : (l : List X) →
    (∀ x, x ∈ l → (P.obj c).eqv (f x) (f' x)) → LEq P c (lmapG f l) (lmapG f' l)
  | [], _ => trivial
  | x :: l, h => ⟨h x (.head _), leq_of_mem f f' l (fun y hy => h y (.tail _ hy))⟩

end L

variable (T : Seq → Prop) {D : ECat.{0, 0}} (K : GTop D) (F : EFun (SynCat T) (ShCat K))

theorem kl_atom_r (k R : Nat) (l : List Nat) (hl : AllLtG k l) {c : D.Ob} (v : Nat → ((F.obj U1).1.obj c).car)
    {E : SObj} (ρ : Nat → (SynCat T).Hom E U1) (e : ((F.obj E).1.obj c).car) (r : RepAt T K F k v ρ e)
    (h : K.cov (FacS T K F k (.atom R l) ρ e)) : force K (NFStr T K F) c v (.atom R l) := by
  let PU := (F.obj U1).1
  let C := SynCat T
  show K.cov (RelS T K F R (lmapG v l))
  refine cov_mono K h (fun d g ⟨E', w, e', h1, s⟩ => ⟨lenG l, E', fun j => C.comp w (ρ (revIdx l j)), e',
    (len_lmapG v l).symm, ?_, ?_⟩)
  · have eq1 : elsL T K F (fun j => C.comp w (ρ (revIdx l j))) (lenG l) e' =
        lmapG (fun i => (F.map (C.comp w (ρ i))).app d e') l := rev_lmap (fun i => (F.map (C.comp w (ρ i))).app d e') l
    rw [eq1, lmap_lmap]
    exact leq_of_mem PU _ _ l (fun x hx => (PU.obj d).trans (fcomp T K F w (ρ x) e') ((PU.obj d).trans
      ((F.map (ρ x)).app_eqv d h1) ((PU.obj d).trans ((F.map (ρ x)).nat g e)
        (PU.map_eqv g (r x (allLt_mem l hl x hx))))))
  · intro N c0 σ v2 hE hv2
    refine N.closed.rel_loc R c0 _ _ (cov_tot T N (fun i => C.comp w (ρ i)) σ hE k) (fun d0 g0 ⟨w0, hw0⟩ => ?_)
    have hr := s N d0 (resV N.M g0 σ) w0 (force_stable N.K N.M _ g0 σ hE) hw0
    refine N.M.rel_resp R d0 _ _ ?_ hr
    show LEq N.M.P d0 (lmapG w0 l) (lmapG (N.M.P.map g0) (lmapG v2 (rangeG (lenG l))))
    rw [← rev_lmap w0 l, lmap_lmap]
    refine leq_of_mem N.M.P _ _ _ (fun j hj => ?_)
    have hjl := mem_rangeG _ j hj
    have hx := allLt_mem l hl _ (revIdx_mem l j hjl)
    have f2 := force_resp N.K N.M _ (ext_res N.M g0 σ (v2 j)) (force_stable N.K N.M _ g0 _ (hv2 j hjl))
    exact (C.comp w (ρ (revIdx l j))).2.2.2.2 N d0 (resV N.M g0 σ) [_] [_] rfl rfl (hw0 _ hx) f2 0 Nat.zero_lt_one

theorem kl_atom_l (hF : FlatF K F) (k R : Nat) (l : List Nat) (hl : AllLtG k l) {c : D.Ob}
    (v : Nat → ((F.obj U1).1.obj c).car) {E : SObj} (ρ : Nat → (SynCat T).Hom E U1) (e : ((F.obj E).1.obj c).car)
    (r : RepAt T K F k v ρ e) (h : force K (NFStr T K F) c v (.atom R l)) :
    K.cov (FacS T K F k (.atom R l) ρ e) := by
  let PU := (F.obj U1).1
  let C := SynCat T
  have h' : K.cov (RelS T K F R (lmapG v l)) := h
  refine K.trans h' (fun d g ⟨m, E2, ρ2, e2, hm, h1, s2⟩ => ?_)
  have hml : m = lenG l := hm.trans (len_lmapG v l)
  subst hml
  rw [lmap_lmap, ← rev_lmap (fun i => PU.map g (v i)) l] at h1
  have hp := leq_mem PU _ _ _ h1
  refine K.trans (hF.pair ((F.obj E).1.map g e) e2) (fun d' g' ⟨E3, u, u2, e3, k1, k2⟩ => ?_)
  let a : Nat → C.Hom E3 U1 := fun j => C.comp u2 (ρ2 j)
  let b : Nat → C.Hom E3 U1 := fun j => C.comp u (ρ (revIdx l j))
  let ps := lmapG (fun j => (j, j)) (rangeG (lenG l))
  have hps : ∀ p, p ∈ ps → (PU.obj d').eqv ((F.map (a p.1)).app d' e3) ((F.map (b p.2)).app d' e3) := by
    intro p hp'
    match mem_lmapG _ hp' with
    | ⟨j, hj, eq⟩ =>
    subst eq
    have hx := allLt_mem l hl _ (revIdx_mem l j (mem_rangeG _ j hj))
    exact (PU.obj d').trans (fcomp T K F u2 (ρ2 j) e3) ((PU.obj d').trans ((F.map (ρ2 j)).app_eqv d' k2)
      ((PU.obj d').trans ((F.map (ρ2 j)).nat g' e2) ((PU.obj d').trans (PU.map_eqv g' (hp j hj))
        ((PU.obj d').symm ((PU.obj d').trans (fcomp T K F u (ρ (revIdx l j)) e3) ((PU.obj d').trans
          ((F.map (ρ (revIdx l j))).app_eqv d' k1) ((PU.obj d').trans ((F.map (ρ (revIdx l j))).nat g' _)
            (PU.map_eqv g' ((PU.obj d).trans ((F.map (ρ (revIdx l j))).nat g e) (PU.map_eqv g (r _ hx)))))))))))
  refine cov_mono K (eqz_pairs T K F hF ps a b e3 hps) (fun d'' g'' ⟨E4, w4, e4, h4, hq⟩ =>
    ⟨E4, C.comp w4 u, e4, ?_, ?_⟩)
  · have k1' : ((F.obj E).1.obj d').eqv ((F.map u).app d' e3) ((F.obj E).1.map (D.comp g' g) e) :=
      ((F.obj E).1.obj d').trans k1 (((F.obj E).1.obj d').symm ((F.obj E).1.map_comp g' g e))
    exact ((F.obj E).1.obj d'').trans (fac_comp T K F u w4 (D.comp g' g) g'' k1' h4)
      ((F.obj E).1.map_resp e (D.hsymm (D.assoc g'' g' g)))
  · have s3 := sem_pre T (C.comp w4 u2) ρ2 s2
    intro N c0 σ v' hE hv'
    have q := s3 N c0 σ (fun j => v' (revIdx l j)) hE (fun j hj => by
      have hx := allLt_mem l hl _ (revIdx_mem l j hj)
      have hpj : (j, j) ∈ ps := lmapG_mem (fun j => (j, j)) (rangeG (lenG l)) (rangeG_mem _ j hj)
      exact (C.htrans (C.assoc w4 u (ρ (revIdx l j))) (C.htrans (C.hsymm (hq (j, j) hpj))
        (C.hsymm (C.assoc w4 u2 (ρ2 j)))) N c0 σ [_] rfl).1 (hv' _ hx))
    have e2' : lmapG (fun j => v' (revIdx l j)) (rangeG (lenG l)) = lmapG v' l := rev_lmap v' l
    show N.M.rel R c0 (lmapG v' l)
    rw [← e2']
    exact q

theorem kl_atom (hF : FlatF K F) (k R : Nat) (l : List Nat) (hl : AllLtG k l) : KLst T K F (.atom R l) k :=
  fun _ v _ ρ e r => ⟨kl_atom_l T K F hF k R l hl v ρ e r, kl_atom_r T K F k R l hl v ρ e r⟩

end Gt

end Found

#print axioms Found.Gt.rev_lmap
#print axioms Found.Gt.revIdx_mem
#print axioms Found.Gt.leq_mem
#print axioms Found.Gt.leq_of_mem
#print axioms Found.Gt.kl_atom
#print axioms Found.Gt.revIdx_top
#print axioms Found.Gt.revIdx_ne
#print axioms Found.Gt.lmapG_congr
#print axioms Found.Gt.allLt_mem
#print axioms Found.Gt.lmap_lmap
#print axioms Found.Gt.kl_atom_r
#print axioms Found.Gt.kl_atom_l
