/-
  lib/ResAffine.lean — T46 shared library: the resultant and discriminant under affine changes x ↦ a x + b
  (a a unit, f monic; any commutative ring), reversal is an involution, and the resultant with a x + b.
  f(ax + b) is scaleX a (taylor b f).
    res_affine     Res_n(f(ax + b), g(ax + b)) = a^(n m) Res_n(f, g)
    disc_affine    Disc(f(ax + b)) = a^m a^((m − 1) m) Disc(f)
    rev_rev        revP_m (revP_m f) ≡ f   (f.length ≤ m + 1)
    res_lin_unit   Res_1(f, b + a x) = a^m f(−b/a)
    demo_affine, demo_rev   integer instances
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RevRes
import lib.DiscScaleX
import lib.ResLinR

namespace LibResAffine
open DetChain LibRing LibDet LibPoly LibSylvRes LibSylvScal LibPolyDer LibTaylorShift LibResCoprime LibResScaleX
  LibResScaleUnit LibRevRes LibResZeroCommon

variable {R : Type} (K : CRing R)

/-- **Res_n(f(ax + b), g(ax + b)) = a^(n(m'+1)) Res_n(f, g)**, f monic of degree m' + 1, a unit. -/
theorem res_affine (n m' : Nat) (f g : List R) (hf : f.length = m' + 2) (hm : cf K f (m' + 1) = K.one)
    (hg : g.length ≤ n + 1) (a u b : R) (hu : K.mul a u = K.one) :
    det K (n + (m' + 1)) (sylv K n (scaleX K a (taylor K b f)) (scaleX K a (taylor K b g)))
      = K.mul (pw K a (n * (m' + 1))) (det K (n + (m' + 1)) (sylv K n f g)) := by
  rw [res_scaleX_unit K n (m' + 1) a u hu, LibResShiftGen.res_shift_gen K n m' f g hf hm hg b]

/-- **Disc(f(ax + b)) = a^(m'+1) a^(m'(m'+1)) Disc(f)** (as Res_m'(f, f')), f monic of degree m' + 1, a unit. -/
theorem disc_affine (m' : Nat) (f : List R) (hf : f.length = m' + 2) (hm : cf K f (m' + 1) = K.one) (a u b : R)
    (hu : K.mul a u = K.one) :
    det K (m' + (m' + 1)) (sylv K m' (scaleX K a (taylor K b f)) (der K (scaleX K a (taylor K b f))))
      = K.mul (pw K a (m' + 1)) (K.mul (pw K a (m' * (m' + 1))) (det K (m' + (m' + 1)) (sylv K m' f (der K f)))) := by
  rw [LibDiscScaleX.disc_scaleX K m' _ a u hu, LibDerTaylor.disc_shift K m' f hf hm b]

theorem rev_rev (m : Nat) (f : List R) (hf : f.length ≤ m + 1) : CEq K (revP K m (revP K m f)) f := fun j => by
  cases Nat.lt_or_ge m j with
  | inl hmj =>
    rw [LibResTop.cf_ge K f j (Nat.le_trans hf hmj)]
    exact LibResTop.cf_ge K (revP K m (revP K m f)) j (Nat.le_trans (Nat.le_of_eq (len_vl _ (m + 1))) hmj)
  | inr hjm =>
    show cf K (vl (fun j => cf K (vl (fun j => cf K f (m - j)) (m + 1)) (m - j)) (m + 1)) j = _
    rw [cf_vl K (m + 1) _ j (Nat.lt_succ_of_le hjm)]
    show cf K (vl (fun j => cf K f (m - j)) (m + 1)) (m - j) = _
    rw [cf_vl K (m + 1) _ (m - j) (Nat.lt_succ_of_le (Nat.sub_le m j))]
    show cf K f (m - (m - j)) = _
    rw [LibResMulFirstAll.sub_sub_self' j m hjm]

/-- **Res_1(f, b + a x) = a^m f(−b u)** for a u = 1, f of degree m. -/
theorem res_lin_unit (m : Nat) (f : List R) (hf : f.length = m + 1) (a u b : R) (hu : K.mul a u = K.one) :
    det K (1 + m) (sylv K 1 f [b, a]) = K.mul (pw K a m) (ev K f (K.neg (K.mul b u))) := by
  have hc : CEq K [b, a] (mulC K a [K.neg (K.neg (K.mul b u)), K.one]) := fun j => by
    cases j with
    | zero =>
      show b = K.mul a (K.neg (K.neg (K.mul b u)))
      calc b = K.mul (K.mul a u) b := by rw [hu]; lib_ring
        _ = _ := by lib_ring
    | succ j =>
      cases j with
      | zero => show a = K.mul a K.one; lib_ring
      | succ j => rfl
  rw [det_ext K _ _ _ (fun i k _ _ => LibResRepeated.sylv_ceq K 1 f _ _ hc i k), res_scal_g,
    LibResLinR.res_lin_r K m f _ hf]

theorem demo_affine : det LibInt.intR (1 + 2)
    (sylv LibInt.intR 1 (scaleX LibInt.intR (-1) (taylor LibInt.intR 4 [2, -3, 1])) (scaleX LibInt.intR (-1) (taylor LibInt.intR 4 [5, 1])))
      = det LibInt.intR (1 + 2) (sylv LibInt.intR 1 [2, -3, 1] [5, 1]) := by rfl

theorem demo_rev : det LibInt.intR (1 + 2) (sylv LibInt.intR 1 (revP LibInt.intR 2 [2, -3, 1]) (revP LibInt.intR 1 [5, 1]))
    = LibInt.intR.mul (sg LibInt.intR (2 * 1)) (det LibInt.intR (1 + 2) (sylv LibInt.intR 1 [2, -3, 1] [5, 1])) := by rfl

end LibResAffine

#print axioms LibResAffine.res_affine
#print axioms LibResAffine.disc_affine
#print axioms LibResAffine.rev_rev
#print axioms LibResAffine.res_lin_unit
#print axioms LibResAffine.demo_affine
#print axioms LibResAffine.demo_rev
