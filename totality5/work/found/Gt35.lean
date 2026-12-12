/-
  T194 (classifying topos), part 35. found/Gt35 — subcanonicity: every
  representable presheaf Hom(-, X) on the syntactic site (C_T, J_T^c) is a
  sheaf. A matching family on a covering sieve is glued by the formula glT;
  the amalgamation holds on every arrow of the sieve (checked on the
  pulled-back covering family), and is unique by separation.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt34

namespace Found

namespace Gt

open Sh

variable (T : Seq → Prop)

/-- the pullback of a countable family along u -/
def pbFam {A B : SObj} (F : CFam T A) (u : (SynCat T).Hom B A) : CFam T B :=
  ⟨fun n => pbObj T (F.u n).2 u.2, fun n => ⟨projF (pbObj T (F.u n).2 u.2) B.n 0, pi1_arr T (F.u n).2 u.2⟩⟩

theorem pb_cov {A B : SObj} (F : CFam T A) (u : (SynCat T).Hom B A)
    (hc : ∀ (N : SModel T) c (ρ : Nat → (N.M.P.obj c).car), force N.K N.M c ρ A.φ → N.K.cov (hitF T N F ρ)) :
    ∀ (N : SModel T) c (ρ : Nat → (N.M.P.obj c).car), force N.K N.M c ρ B.φ → N.K.cov (hitF T N (pbFam T F u) ρ) := by
  intro N c ρ hφ
  have W1 := exN_wit N.K N.M u.1 A.n ρ (u.2.2.2.1 N c ρ hφ)
  refine N.K.trans W1 (fun d g ⟨ys, hl, ff⟩ => ?_)
  have hA := (u.2.2.1 N d (resV N.M g ρ) ys hl ff).2
  refine cov_mono N.K (hc N d _ hA) (fun e h ⟨n, σ, ys2, hl2, he2, fu⟩ => ?_)
  match pull_hit T u (F.u n) N g h ρ ys hl ff σ ys2 hl2 he2 fu with
  | ⟨σ', ys', hl', he', hf'⟩ => exact ⟨n, σ', ys', hl', he', hf'⟩

theorem yo_sheaf (K : CP.Classical') (X : SObj) : IsSheaf (JTc T K) (yo (SynCat T) X) := by
  intro A S hS m
  match hS with
  | ⟨F, hF, hcov⟩ =>
  let C := SynCat T
  let mx : (n : Nat) → C.Hom (F.B n) X := fun n => m.x (F.u n) (hF n)
  have hag : PbAgree T F mx := fun n k => by
    let π' : C.Hom (pbObj T (F.u n).2 (F.u k).2) (F.B k) := ⟨_, pi1_arr T (F.u n).2 (F.u k).2⟩
    let π : C.Hom (pbObj T (F.u n).2 (F.u k).2) (F.B n) := ⟨_, pi2_arr T (F.u n).2 (F.u k).2⟩
    have sq : C.heq (C.comp π' (F.u k)) (C.comp π (F.u n)) := pb_square T (F.u n).2 (F.u k).2
    have r : C.heq (C.comp π' (mx k)) (C.comp π (mx n)) :=
      C.htrans (C.hsymm (m.compat (F.u k) (hF k) π'))
        (C.htrans (m.resp (S.stable (hF k) π') (S.stable (hF n) π) sq) (m.compat (F.u n) (hF n) π))
    exact r
  let a : C.Hom A X := ⟨glT T F mx, glT_arr T F mx hcov (cmp_of T F mx hag)⟩
  refine ⟨⟨a, fun B u hu => ?_⟩, fun a1 a2 h1 h2 => ?_⟩
  · refine sep_arr T (pbFam T F u) (pb_cov T F u hcov) (C.comp u a).2 (m.x u hu).2 (fun n => ?_)
    let π' : C.Hom (pbObj T (F.u n).2 u.2) B := (pbFam T F u).u n
    let π : C.Hom (pbObj T (F.u n).2 u.2) (F.B n) := ⟨_, pi2_arr T (F.u n).2 u.2⟩
    have sq : C.heq (C.comp π' u) (C.comp π (F.u n)) := pb_square T (F.u n).2 u.2
    have r : C.heq (C.comp π' (C.comp u a)) (C.comp π' (m.x u hu)) :=
      C.htrans (C.hsymm (C.assoc π' u a))
      (C.htrans (C.comp_resp sq (C.hrefl a))
      (C.htrans (C.assoc π (F.u n) a)
      (C.htrans (C.comp_resp (C.hrefl π) (glT_amalg T F mx (cmp_of T F mx hag) n))
      (C.htrans (C.hsymm (m.compat (F.u n) (hF n) π))
      (C.htrans (m.resp (S.stable (hF n) π) (S.stable hu π') (C.hsymm sq))
        (m.compat u hu π'))))))
    exact r
  · exact sep_arr T F hcov a1.2 a2.2 (fun n => C.htrans (h1 _ (F.u n) (hF n)) (C.hsymm (h2 _ (F.u n) (hF n))))

end Gt

end Found

#print axioms Found.Gt.pb_cov
#print axioms Found.Gt.yo_sheaf
