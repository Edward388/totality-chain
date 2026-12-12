/-
  T194 (classifying topos), part 34. found/Gt34 — separation for the
  syntactic site: two arrows B → X that agree after composing with every
  member of a covering family are equal.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt33

namespace Found

namespace Gt

open Sh

variable (T : Seq → Prop) {B X : SObj} (G : CFam T B)

theorem sep_dir (hcov : ∀ (N : SModel T) c (ρ : Nat → (N.M.P.obj c).car), force N.K N.M c ρ B.φ →
      N.K.cov (hitF T N G ρ)) {g h : GFm} (hg : IsArr T B X g) (hh : IsArr T B X h)
    (hgh : ∀ n (N : SModel T) c (ρ : Nat → (N.M.P.obj c).car) zs, lenG zs = X.n →
      force N.K N.M c (extLV N.M ρ zs) (compF B.n X.n (G.u n).1 g) →
      force N.K N.M c (extLV N.M ρ zs) (compF B.n X.n (G.u n).1 h))
    (N : SModel T) {c : N.D.Ob} (ρ : Nat → (N.M.P.obj c).car) (zs : List (N.M.P.obj c).car) (hl : lenG zs = X.n)
    (fg : force N.K N.M c (extLV N.M ρ zs) g) : force N.K N.M c (extLV N.M ρ zs) h := by
  have hB := (hg.2.1 N c ρ zs hl fg).1
  refine force_local N.K N.M N.closed _ _ _ (hcov N c ρ hB) (fun d f ⟨n, σ, ys, hyl, he, hf⟩ => ?_)
  let ρd := resV N.M f ρ
  let zsd := lmapG (N.M.P.map f) zs
  have hzl : lenG zsd = X.n := (len_lmapG _ zs).trans hl
  refine force_resp N.K N.M _ (fun i => (N.M.P.obj d).symm (res_block N.M f ρ zs i)) ?_
  have fg' := force_resp N.K N.M _ (res_block N.M f ρ zs) (force_stable N.K N.M _ f _ fg)
  have g2 : force N.K N.M d (extLV N.M (extLV N.M σ ys) zsd) g :=
    force_agree N.K N.M _ (X.n + B.n) hg.1
      (agree_blocks N.M _ _ _ _ X.n B.n hzl hzl
        (fun i hi => by
          rw [extLV_lt N.M ρd (extLV N.M σ ys) zsd i (by rw [hzl]; exact hi)]
          exact (N.M.P.obj d).refl _)
        (fun j hj => (N.M.P.obj d).symm (he j hj))) fg'
  have cg : force N.K N.M d (extLV N.M σ zsd) (compF B.n X.n (G.u n).1 g) :=
    exN_of N.K N.M _ B.n _ ys hyl ((force_body N.K N.M (G.u n).1 g B.n X.n hg.1 σ zsd ys hyl hzl).2 ⟨hf, g2⟩)
  have ch := hgh n N d σ zsd hzl cg
  refine force_local N.K N.M N.closed _ _ _ (exN_wit N.K N.M _ B.n _ ch) (fun e k ⟨ys', hyl', fb⟩ => ?_)
  have b := body_at T (Y := B) (Z := X) N hh.1 k σ zsd hzl ys' hyl' fb
  have hyk : lenG (lmapG (N.M.P.map k) ys) = B.n := (len_lmapG _ ys).trans hyl
  have hf' := force_resp N.K N.M _ (res_block N.M k σ ys) (force_stable N.K N.M _ k _ hf)
  have fn := (G.u n).2.2.2.2 N e (resV N.M k σ) ys' _ hyl' hyk b.1 hf'
  refine force_resp N.K N.M _ (fun i => (N.M.P.obj e).symm (res_block N.M k ρd zsd i)) ?_
  refine force_agree N.K N.M _ (X.n + B.n) hh.1
    (agree_blocks N.M _ _ _ _ X.n B.n ((len_lmapG _ zsd).trans hzl) ((len_lmapG _ zsd).trans hzl)
      (fun i hi => by
        rw [extLV_lt N.M (extLV N.M (resV N.M k σ) ys') (resV N.M k ρd) _ i
          (by rw [len_lmapG, hzl]; exact hi)]
        exact (N.M.P.obj e).refl _)
      (fun j hj => (N.M.P.obj e).trans (fn j hj) ((N.M.P.obj e).trans
        ((N.M.P.obj e).symm (res_block N.M k σ ys j)) (N.M.P.map_eqv k (he j hj))))) b.2

theorem sep_arr (hcov : ∀ (N : SModel T) c (ρ : Nat → (N.M.P.obj c).car), force N.K N.M c ρ B.φ →
      N.K.cov (hitF T N G ρ)) {g h : GFm} (hg : IsArr T B X g) (hh : IsArr T B X h)
    (hgh : ∀ n, ArrEq T X (compF B.n X.n (G.u n).1 g) (compF B.n X.n (G.u n).1 h)) : ArrEq T X g h :=
  fun N _ ρ zs hl => ⟨sep_dir T G hcov hg hh (fun n N _ ρ zs hl => (hgh n N _ ρ zs hl).1) N ρ zs hl,
    sep_dir T G hcov hh hg (fun n N _ ρ zs hl => (hgh n N _ ρ zs hl).2) N ρ zs hl⟩

end Gt

end Found

#print axioms Found.Gt.sep_dir
#print axioms Found.Gt.sep_arr
