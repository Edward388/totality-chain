/-
  T194 (classifying topos), part 37. found/Gt37 — reading composites: a
  composite f ; g holds at (x̄, z̄) iff locally some ȳ has f(x̄, ȳ) and
  g(ȳ, z̄); in particular, given f(x̄, ȳ), the composite gives g(ȳ, z̄).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt36

namespace Found

namespace Gt

open Sh

variable (T : Seq → Prop) {X Y Z : SObj} {f g : GFm}

theorem comp_intro (hg : FVg (Z.n + Y.n) g) (N : SModel T) {c : N.D.Ob} (σ : Nat → (N.M.P.obj c).car)
    (ys zs : List (N.M.P.obj c).car) (hyl : lenG ys = Y.n) (hzl : lenG zs = Z.n)
    (ff : force N.K N.M c (extLV N.M σ ys) f) (fg : force N.K N.M c (extLV N.M (extLV N.M σ ys) zs) g) :
    force N.K N.M c (extLV N.M σ zs) (compF Y.n Z.n f g) :=
  exN_of N.K N.M _ Y.n _ ys hyl ((force_body N.K N.M f g Y.n Z.n hg σ zs ys hyl hzl).2 ⟨ff, fg⟩)

theorem comp_elim (hf : IsArr T X Y f) (hg : IsArr T Y Z g) (N : SModel T) {c : N.D.Ob} (σ : Nat → (N.M.P.obj c).car)
    (ys zs : List (N.M.P.obj c).car) (hyl : lenG ys = Y.n) (hzl : lenG zs = Z.n)
    (fc : force N.K N.M c (extLV N.M σ zs) (compF Y.n Z.n f g)) (ff : force N.K N.M c (extLV N.M σ ys) f) :
    force N.K N.M c (extLV N.M (extLV N.M σ ys) zs) g := by
  refine force_local N.K N.M N.closed _ _ _ (exN_wit N.K N.M _ Y.n _ fc) (fun d k ⟨ys', hyl', fb⟩ => ?_)
  have b := body_at T (Y := Y) (Z := Z) N hg.1 k σ zs hzl ys' hyl' fb
  have hyk : lenG (lmapG (N.M.P.map k) ys) = Y.n := (len_lmapG _ ys).trans hyl
  have hzk : lenG (lmapG (N.M.P.map k) zs) = Z.n := (len_lmapG _ zs).trans hzl
  have ff' := force_resp N.K N.M _ (res_block N.M k σ ys) (force_stable N.K N.M _ k _ ff)
  have fn := hf.2.2.2 N d (resV N.M k σ) ys' _ hyl' hyk b.1 ff'
  have g1 : force N.K N.M d (extLV N.M (extLV N.M (resV N.M k σ) (lmapG (N.M.P.map k) ys)) (lmapG (N.M.P.map k) zs)) g :=
    force_agree N.K N.M _ (Z.n + Y.n) hg.1
      (agree_blocks N.M _ _ _ _ Z.n Y.n hzk hzk
        (fun i hi => by
          rw [extLV_lt N.M (extLV N.M (resV N.M k σ) ys') (extLV N.M (resV N.M k σ) (lmapG (N.M.P.map k) ys)) _ i
            (by rw [hzk]; exact hi)]
          exact (N.M.P.obj d).refl _)
        fn) b.2
  exact force_resp N.K N.M _ (fun n => (N.M.P.obj d).symm ((N.M.P.obj d).trans
    (res_block N.M k (extLV N.M σ ys) zs n) (extLV_eqv N.M (res_block N.M k σ ys) _ n))) g1

end Gt

end Found

#print axioms Found.Gt.comp_intro
#print axioms Found.Gt.comp_elim
