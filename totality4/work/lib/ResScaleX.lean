/-
  lib/ResScaleX.lean — T46 shared library: the resultant under the scaling x ↦ c x (any commutative ring).
  scaleX c f has coefficients c^j f_j (it is f(c x)). With row weights c^i (rows i < n) and c^(i − n) (rows i ≥ n),
  the row-weighted Sylvester matrix of (f(cx), g(cx)) is the column-weighted (c^k) one of (f, g), so
    (Π_rows weights) · Res_n(f(cx), g(cx)) = (Π_(k < n + m) c^k) · Res_n(f, g).
    cf_scaleX, len_scaleX, cf_zs_scale, sylv_scale, det_cscale, res_scaleX_mul
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DerTaylor
import lib.VandEval
import lib.DetCol

namespace LibResScaleX
open DetChain LibRing LibDet LibPoly LibDetPolyList LibSylvRes LibSylvScal LibVandEval

variable {R : Type} (K : CRing R)

def scaleX (c : R) : List R → List R
  | [] => []
  | a :: p => a :: mulC K c (scaleX c p)

theorem len_scaleX (c : R) : ∀ f : List R, (scaleX K c f).length = f.length
  | [] => rfl
  | _ :: p => congrArg Nat.succ ((LibEulerFF.len_map _ _).trans (len_scaleX c p))

theorem cf_scaleX (c : R) : ∀ (f : List R) (j : Nat), cf K (scaleX K c f) j = K.mul (pw K c j) (cf K f j)
  | [], _ => by show K.zero = K.mul _ K.zero; lib_ring
  | a :: p, 0 => by show a = K.mul K.one a; lib_ring
  | a :: p, j + 1 => by
    show cf K (mulC K c (scaleX K c p)) j = K.mul (K.mul (pw K c j) c) (cf K p j)
    rw [cf_mulC, cf_scaleX c p j]; lib_ring

theorem cf_zs_scale (c : R) (f : List R) : ∀ i k : Nat,
    K.mul (pw K c i) (cf K (zeros K i ++ scaleX K c f) k) = K.mul (pw K c k) (cf K (zeros K i ++ f) k)
  | 0, k => by
    show K.mul K.one (cf K (scaleX K c f) k) = K.mul (pw K c k) (cf K f k)
    rw [cf_scaleX]; lib_ring
  | i + 1, 0 => by show K.mul (pw K c (i + 1)) K.zero = K.mul (pw K c 0) K.zero; lib_ring
  | i + 1, k + 1 => by
    show K.mul (K.mul (pw K c i) c) (cf K (zeros K i ++ scaleX K c f) k) = K.mul (K.mul (pw K c k) c) (cf K (zeros K i ++ f) k)
    have ih := cf_zs_scale c f i k
    calc _ = K.mul c (K.mul (pw K c i) (cf K (zeros K i ++ scaleX K c f) k)) := by lib_ring
      _ = K.mul c (K.mul (pw K c k) (cf K (zeros K i ++ f) k)) := by rw [ih]
      _ = _ := by lib_ring

def rowW (n : Nat) (c : R) (i : Nat) : R := cond (Nat.blt i n) (pw K c i) (pw K c (i - n))

theorem sylv_scale (n : Nat) (c : R) (f g : List R) (i k : Nat) :
    K.mul (rowW K n c i) (sylv K n (scaleX K c f) (scaleX K c g) i k) = K.mul (pw K c k) (sylv K n f g i k) := by
  show K.mul (cond (Nat.blt i n) (pw K c i) (pw K c (i - n)))
      (cf K (cond (Nat.blt i n) (zeros K i ++ scaleX K c f) (zeros K (i - n) ++ scaleX K c g)) k)
    = K.mul (pw K c k) (cf K (cond (Nat.blt i n) (zeros K i ++ f) (zeros K (i - n) ++ g)) k)
  cases Nat.blt i n with
  | true => exact cf_zs_scale K c f i k
  | false => exact cf_zs_scale K c g (i - n) k

/-- Column scaling: det(c_k A_ik) = (Π c_k) det A. -/
theorem det_cscale (N : Nat) (w : Nat → R) (A : Nat → Nat → R) :
    det K N (fun i k => K.mul (w k) (A i k)) = K.mul (pF K w N) (det K N A) := by
  rw [← LibDetCol.tr K (fun i k => K.mul (w k) (A i k)) N, det_rscale K N w (fun i j => A j i), LibDetCol.tr K A N]

/-- **(Π row weights) · Res_n(f(cx), g(cx)) = (Π_(k<n+m) c^k) · Res_n(f, g).** -/
theorem res_scaleX_mul (n m : Nat) (c : R) (f g : List R) :
    K.mul (pF K (rowW K n c) (n + m)) (det K (n + m) (sylv K n (scaleX K c f) (scaleX K c g)))
      = K.mul (pF K (fun k => pw K c k) (n + m)) (det K (n + m) (sylv K n f g)) := by
  rw [← det_rscale K (n + m) (rowW K n c), ← det_cscale K (n + m) (fun k => pw K c k)]
  exact det_ext K _ _ _ (fun i k _ _ => sylv_scale K n c f g i k)

end LibResScaleX

#print axioms LibResScaleX.len_scaleX
#print axioms LibResScaleX.cf_scaleX
#print axioms LibResScaleX.cf_zs_scale
#print axioms LibResScaleX.sylv_scale
#print axioms LibResScaleX.det_cscale
#print axioms LibResScaleX.res_scaleX_mul
