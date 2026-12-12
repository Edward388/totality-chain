/-
  T194 (classifying topos), part 53. found/Gt53 — toward models from flat
  continuous functors F : C_T → Sh(D, K): the terminal arrows A → 1, the
  covering U1 → 1, so F(U1) is locally inhabited; locally, any k elements
  of F(U1) are the images of one element e ∈ F(E) under arrows ρ_i : E → U1.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt52

namespace Found

namespace Gt

open Sh

variable (T : Seq → Prop)

theorem bang_arr (A : SObj) : IsArr T A oneO A.φ :=
  ⟨by show FVg (0 + A.n) A.φ; rw [Nat.zero_add]; exact A.fv,
   fun _ _ _ ys hl h => match ys, hl with
     | [], _ => ⟨h, trivial⟩,
   fun _ _ _ h => h,
   fun _ _ _ _ _ _ _ _ _ i hi => absurd hi (Nat.not_lt_zero i)⟩

def bang (A : SObj) : (SynCat T).Hom A oneO := ⟨A.φ, bang_arr T A⟩

/-- the sieve of arrows into 1 whose source has an element-arrow -/
def S1 : Sieve (SynCat T) oneO where
  S := fun {B} _ => ∃ _ : (SynCat T).Hom B U1, True
  resp := fun _ h => h
  stable := fun {_ _} {_} ⟨a, _⟩ g => ⟨(SynCat T).comp g a, trivial⟩

theorem s1_cov (Kc : CP.Classical') : (JTc T Kc).cov (S1 T) :=
  ⟨⟨fun _ => U1, fun _ => bang T U1⟩, fun _ => ⟨(SynCat T).id U1, trivial⟩, fun N c σ _ =>
    cov_mono N.K (N.K.top c) (fun _ g _ => ⟨0, resV N.M g σ, [], rfl, fun i hi => absurd hi (Nat.not_lt_zero i), trivial⟩)⟩

/-- U1 → 1 is a covering family -/
theorem u1_cov (Kc : CP.Classical') : (JTc T Kc).cov (maxS (C := SynCat T) oneO) :=
  ⟨⟨fun _ => U1, fun _ => bang T U1⟩, fun _ => trivial, fun N c σ _ =>
    cov_mono N.K (N.K.top c) (fun _ g _ => ⟨0, resV N.M g σ, [], rfl, fun i hi => absurd hi (Nat.not_lt_zero i), trivial⟩)⟩

section F

variable {D : ECat.{0, 0}} (K : GTop D) (F : EFun (SynCat T) (ShCat K))

/-- e ∈ F(E) represents the k values v through ρ -/
def RepAt (k : Nat) {c : D.Ob} (v : Nat → ((F.obj U1).1.obj c).car) {E : SObj} (ρ : Nat → (SynCat T).Hom E U1)
    (e : ((F.obj E).1.obj c).car) : Prop :=
  ∀ i, i < k → ((F.obj U1).1.obj c).eqv ((F.map (ρ i)).app c e) (v i)

/-- stages where the k values are represented -/
def RepS (k : Nat) {c : D.Ob} (v : Nat → ((F.obj U1).1.obj c).car) : Sieve D c where
  S := fun {d} g => ∃ (E : SObj) (ρ : Nat → (SynCat T).Hom E U1) (e : ((F.obj E).1.obj d).car),
    RepAt T K F k (fun i => (F.obj U1).1.map g (v i)) ρ e
  resp := fun h ⟨E, ρ, e, r⟩ => ⟨E, ρ, e, fun i hi => ((F.obj U1).1.obj _).trans (r i hi) ((F.obj U1).1.map_resp (v i) h)⟩
  stable := fun {_ _} {g} ⟨E, ρ, e, r⟩ h => ⟨E, ρ, (F.obj E).1.map h e, fun i hi =>
    ((F.obj U1).1.obj _).trans ((F.map (ρ i)).nat h e) (((F.obj U1).1.obj _).trans ((F.obj U1).1.map_eqv h (r i hi))
      (((F.obj U1).1.obj _).symm ((F.obj U1).1.map_comp h g (v i))))⟩

def InhU (c : D.Ob) : Sieve D c where
  S := fun {d} _ => ∃ _ : ((F.obj U1).1.obj d).car, True
  resp := fun _ h => h
  stable := fun {_ _} {_} ⟨p, _⟩ g => ⟨(F.obj U1).1.map g p, trivial⟩

theorem inhU_cov (Kc : CP.Classical') (hF : FlatF K F) (hC : ContF (JTc T Kc) K F) (c : D.Ob) :
    K.cov (InhU T K F c) :=
  K.trans (hF.ne c) (fun d _ ⟨A, x, _⟩ =>
    cov_mono K (hC oneO (S1 T) (s1_cov T Kc) d ((F.map (bang T A)).app d x))
      (fun e _ ⟨_, _, ⟨a, _⟩, z, _⟩ => ⟨(F.map a).app e z, trivial⟩))

theorem rep_ex (hF : FlatF K F) (hinh : ∀ c, K.cov (InhU T K F c)) :
    (k : Nat) → ∀ (c : D.Ob) (v : Nat → ((F.obj U1).1.obj c).car), K.cov (RepS T K F k v)
  | 0, c, _ => cov_mono K (hinh c) (fun _ _ ⟨p, _⟩ => ⟨U1, fun _ => (SynCat T).id U1, p,
      fun i hi => absurd hi (Nat.not_lt_zero i)⟩)
  | k + 1, c, v => K.trans (rep_ex hF hinh k c v) (fun d g ⟨E, ρ, e, r⟩ =>
      cov_mono K (hF.pair e ((F.obj U1).1.map g (v k))) (fun d' h ⟨E', u, w, e', h1, h2⟩ => by
        let P := (F.obj U1).1
        refine ⟨E', pickV k (fun i => (SynCat T).comp u (ρ i)) w, e', fun i hi => ?_⟩
        match Nat.decLt i k with
        | isTrue h' =>
          rw [pick_lt _ w h']
          exact (P.obj d').trans (F.map_comp u (ρ i) d' e') ((P.obj d').trans
            ((F.map (ρ i)).app_eqv d' h1) ((P.obj d').trans ((F.map (ρ i)).nat h e) ((P.obj d').trans
              (P.map_eqv h (r i h')) ((P.obj d').symm (P.map_comp h g (v i))))))
        | isFalse h' =>
          have e' : i = k := Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_not_lt h')
          subst e'
          rw [pick_eq]
          exact (P.obj d').trans h2 ((P.obj d').symm (P.map_comp h g (v i)))))

end F

end Gt

end Found

#print axioms Found.Gt.bang_arr
#print axioms Found.Gt.u1_cov
#print axioms Found.Gt.RepS
#print axioms Found.Gt.s1_cov
#print axioms Found.Gt.inhU_cov
#print axioms Found.Gt.rep_ex
