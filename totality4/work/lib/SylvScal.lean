/-
  lib/SylvScal.lean — T46 shared library: scaling rules for the Sylvester resultant (deg f = m, deg g = n):
    cf_zeros_mulC     coefficients of x^j · (c g) = c · coefficients of x^j · g
    res_scal_g        Res(f, c g) = c^m Res(f, g)
    res_scal_f        Res(c f, g) = c^n Res(f, g)
    cf_zeros_single   coefficients of a x^i = a δ_ik
    res_const         Res(f, a) = a^m   (n = 0)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SylvRes
import lib.DetRowsSmul
import lib.CharLin
import lib.DetScale

namespace LibSylvScal
open DetChain LibRing LibDet LibPoly LibDetPolyList LibSylvRes LibDetRowsSmul

variable {R : Type} (K : CRing R)

theorem cf_mulC (c : R) : ∀ (g : List R) (k : Nat), cf K (mulC K c g) k = K.mul c (cf K g k)
  | [], _ => by show K.zero = K.mul c K.zero; lib_ring
  | _ :: _, 0 => rfl
  | _ :: g, k + 1 => cf_mulC c g k

theorem cf_zeros_mulC (c : R) (g : List R) : ∀ (j k : Nat), cf K (zeros K j ++ mulC K c g) k = K.mul c (cf K (zeros K j ++ g) k)
  | 0, k => cf_mulC K c g k
  | _ + 1, 0 => by show K.zero = K.mul c K.zero; lib_ring
  | j + 1, k + 1 => cf_zeros_mulC c g j k

theorem not_lt_blt {i n : Nat} (h : n ≤ i) : Nat.blt i n = false := ble_false_of (fun h' => Nat.not_succ_le_self i (Nat.le_trans h' h))

/-- **Res(f, c g) = c^m Res(f, g).** -/
theorem res_scal_g (m n : Nat) (f g : List R) (c : R) :
    det K (n + m) (sylv K n f (mulC K c g)) = K.mul (pw K c m) (det K (n + m) (sylv K n f g)) :=
  det_rows_smul K (n + m) c n m (Nat.le_refl _) _ _
    (fun i k hni _ => by
      show cf K (cond (Nat.blt i n) (zeros K i ++ f) (zeros K (i - n) ++ mulC K c g)) k
        = K.mul c (cf K (cond (Nat.blt i n) (zeros K i ++ f) (zeros K (i - n) ++ g)) k)
      rw [not_lt_blt hni]; exact cf_zeros_mulC K c g (i - n) k)
    (fun i k _ hor => by
      show cf K (cond (Nat.blt i n) (zeros K i ++ f) (zeros K (i - n) ++ mulC K c g)) k
        = cf K (cond (Nat.blt i n) (zeros K i ++ f) (zeros K (i - n) ++ g)) k
      match hor with
      | Or.inl h => rw [LibSylvRes.blt_true h]; rfl
      | Or.inr h => exact absurd h (Nat.not_le_of_lt ‹i < n + m›))

/-- **Res(c f, g) = c^n Res(f, g).** -/
theorem res_scal_f (m n : Nat) (f g : List R) (c : R) :
    det K (n + m) (sylv K n (mulC K c f) g) = K.mul (pw K c n) (det K (n + m) (sylv K n f g)) :=
  det_rows_smul K (n + m) c 0 n (Nat.le_trans (Nat.le_of_eq (Nat.zero_add n)) (Nat.le_add_right n m)) _ _
    (fun i k _ hi => by
      have hi' : i < n := Nat.lt_of_lt_of_le hi (Nat.le_of_eq (Nat.zero_add n))
      show cf K (cond (Nat.blt i n) (zeros K i ++ mulC K c f) (zeros K (i - n) ++ g)) k
        = K.mul c (cf K (cond (Nat.blt i n) (zeros K i ++ f) (zeros K (i - n) ++ g)) k)
      rw [LibSylvRes.blt_true hi']; exact cf_zeros_mulC K c f i k)
    (fun i k _ hor => by
      show cf K (cond (Nat.blt i n) (zeros K i ++ mulC K c f) (zeros K (i - n) ++ g)) k
        = cf K (cond (Nat.blt i n) (zeros K i ++ f) (zeros K (i - n) ++ g)) k
      match hor with
      | Or.inl h => exact absurd h (Nat.not_lt_zero i)
      | Or.inr h => rw [not_lt_blt (Nat.le_trans (Nat.le_of_eq (Nat.zero_add n).symm) h)]; rfl)

theorem cf_zeros_single (a : R) : ∀ (i k : Nat), cf K (zeros K i ++ [a]) k = K.mul a (idM K i k)
  | 0, 0 => by
    show a = K.mul a K.one; lib_ring
  | 0, k + 1 => by
    show K.zero = _; rw [LibCharLin.idM_zero_succ]; lib_ring
  | i + 1, 0 => by
    show K.zero = _; rw [LibCharLin.idM_succ_zero]; lib_ring
  | i + 1, k + 1 => by
    show cf K (zeros K i ++ [a]) k = _; rw [LibCharLin.idM_succ]; exact cf_zeros_single a i k

/-- **Res(f, a) = a^m.** -/
theorem res_const (m : Nat) (f : List R) (a : R) : det K (0 + m) (sylv K 0 f [a]) = pw K a m := by
  rw [det_ext K (0 + m) _ (fun i k => K.mul a (idM K i k)) (fun i k _ _ => by
    show cf K (cond (Nat.blt i 0) (zeros K i ++ f) (zeros K (i - 0) ++ [a])) k = _
    rw [not_lt_blt (Nat.zero_le i)]; exact cf_zeros_single K a i k), LibDetScale.det_smul, det_ident]
  rw [Nat.zero_add]; lib_ring

end LibSylvScal

#print axioms LibSylvScal.cf_mulC
#print axioms LibSylvScal.cf_zeros_mulC
#print axioms LibSylvScal.not_lt_blt
#print axioms LibSylvScal.res_scal_g
#print axioms LibSylvScal.res_scal_f
#print axioms LibSylvScal.cf_zeros_single
#print axioms LibSylvScal.res_const
