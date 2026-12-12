/-
  lib/DerTaylor.lean — T46 shared library: the derivative commutes with the Taylor shift, and the
  discriminant and resultant under translation (any commutative ring, f monic, no splitting):
    taylor_ceq      CEq p q ⇒ CEq (taylor s p) (taylor s q)
    der_cons        der (a :: p) ≡ p + x · der p
    der_taylor      der (f(x + s)) ≡ (der f)(x + s)
    sylv_ceq_f      the Sylvester matrix only sees the coefficients of f
    disc_shift      Disc(f(x + t)) = Disc(f)
    res_shift_one   Res(f, g(x + t)) = Res(f(x − t), g)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ResShiftGen
import lib.DiscScal

namespace LibDerTaylor
open DetChain LibRing LibSum LibDet LibPoly LibDetPolyList LibSylvRes LibSylvScal LibCfMul LibPolyDer LibDerMul
  LibTaylorShift LibResCoprime LibTaylorLin LibPowShift

variable {R : Type} (K : CRing R)

theorem taylor_ceq (s : R) (p q : List R) (h : CEq K p q) : CEq K (taylor K s p) (taylor K s q) := fun k => by
  rw [taylor_sum K s p (p.length + q.length) (Nat.le_add_right _ _) k,
    taylor_sum K s q (p.length + q.length) (Nat.le_add_left _ _) k]
  exact sum_ext (toSemi K) _ _ (fun l => by show K.mul (cf K p l) _ = K.mul (cf K q l) _; rw [h l]) _

theorem der_cons (a : R) (p : List R) : CEq K (der K (a :: p)) (addP K p (K.zero :: der K p)) := fun j => by
  rw [cf_der, cf_addP]
  cases j with
  | zero => show K.mul (K.add K.one K.zero) (cf K p 0) = K.add (cf K p 0) K.zero; lib_ring
  | succ j =>
    show K.mul (K.add K.one (castN K (j + 1))) (cf K p (j + 1)) = K.add (cf K p (j + 1)) (cf K (der K p) j)
    rw [cf_der]; lib_ring

theorem der_addP (p q : List R) : CEq K (der K (addP K p q)) (addP K (der K p) (der K q)) := fun j => by
  rw [cf_der, cf_addP, cf_addP, cf_der, cf_der]; lib_ring

/-- **der (f(x + s)) ≡ (der f)(x + s).** -/
theorem der_taylor (s : R) : ∀ f : List R, CEq K (der K (taylor K s f)) (taylor K s (der K f))
  | [] => fun _ => rfl
  | a :: p => fun j => by
    have ih := der_taylor s p
    -- left side
    have hL : cf K (der K (taylor K s (a :: p))) j
        = K.add (cf K (taylor K s p) j) (K.add (cf K (K.zero :: der K (taylor K s p)) j) (K.mul s (cf K (der K (taylor K s p)) j))) := by
      rw [cf_der, cf_taylor_cons]
      show K.mul (castN K (j + 1)) (K.add (cf K [a] (j + 1)) (K.add (cf K (taylor K s p) j) (K.mul s (cf K (taylor K s p) (j + 1))))) = _
      have h0 : cf K [a] (j + 1) = K.zero := rfl
      rw [h0]
      cases j with
      | zero =>
        show _ = K.add _ (K.add K.zero (K.mul s (cf K (der K (taylor K s p)) 0)))
        rw [cf_der]; show K.mul (K.add K.one K.zero) _ = _; lib_ring
      | succ j =>
        show _ = K.add _ (K.add (cf K (der K (taylor K s p)) j) (K.mul s (cf K (der K (taylor K s p)) (j + 1))))
        rw [cf_der, cf_der]
        have hc : castN K (j + 1 + 1) = K.add K.one (castN K (j + 1)) := rfl
        rw [hc]
        lib_ring
    -- right side
    have hR : cf K (taylor K s (der K (a :: p))) j
        = K.add (cf K (taylor K s p) j) (K.add (cf K (K.zero :: taylor K s (der K p)) j) (K.mul s (cf K (taylor K s (der K p)) j))) := by
      rw [taylor_ceq K s _ _ (der_cons K a p) j, taylor_add, cf_addP, cf_taylor_cons]
      have h0 : cf K [K.zero] j = K.zero := by cases j with | zero => rfl | succ j => rfl
      rw [h0]; lib_ring
    rw [hL, hR, ih j]
    cases j with
    | zero => rfl
    | succ j => show K.add _ (K.add (cf K (der K (taylor K s p)) j) _) = K.add _ (K.add (cf K (taylor K s (der K p)) j) _); rw [ih j]

theorem sylv_ceq_f (n : Nat) (f f' g : List R) (h : CEq K f f') (i k : Nat) : sylv K n f g i k = sylv K n f' g i k := by
  show cf K (cond (Nat.blt i n) (zeros K i ++ f) (zeros K (i - n) ++ g)) k = cf K (cond (Nat.blt i n) (zeros K i ++ f') (zeros K (i - n) ++ g)) k
  cases Nat.blt i n with
  | false => rfl
  | true =>
    show cf K (zeros K i ++ f) k = cf K (zeros K i ++ f') k
    exact LibResTop.cf_zeros_congr K f f' h i k

/-- **Disc(f(x + t)) = Disc(f)** (as Res(f, f')) for every monic f of degree m' + 1. -/
theorem disc_shift (m' : Nat) (f : List R) (hf : f.length = m' + 2) (hm : cf K f (m' + 1) = K.one) (t : R) :
    det K (m' + (m' + 1)) (sylv K m' (taylor K t f) (der K (taylor K t f)))
      = det K (m' + (m' + 1)) (sylv K m' f (der K f)) := by
  rw [det_ext K _ _ _ (fun i k _ _ => LibResRepeated.sylv_ceq K m' _ _ _ (der_taylor K t f) i k)]
  exact LibResShiftGen.res_shift_gen K m' m' f (der K f) hf hm (Nat.le_of_eq (len_der K m' f hf)) t

theorem taylor_back (t : R) (f : List R) : CEq K (taylor K t (taylor K (K.neg t) f)) f := fun c => by
  rw [taylor_comp, show K.add t (K.neg t) = K.zero by lib_ring, taylor_zero]

/-- **Res(f, g(x + t)) = Res(f(x − t), g)** for f monic of degree m' + 1, deg g ≤ n. -/
theorem res_shift_one (n m' : Nat) (f g : List R) (hf : f.length = m' + 2) (hm : cf K f (m' + 1) = K.one)
    (hg : g.length ≤ n + 1) (t : R) :
    det K (n + (m' + 1)) (sylv K n f (taylor K t g)) = det K (n + (m' + 1)) (sylv K n (taylor K (K.neg t) f) g) := by
  have hF : (taylor K (K.neg t) f).length = m' + 2 := (len_taylor K _ f).trans hf
  have hM : cf K (taylor K (K.neg t) f) (m' + 1) = K.one := (cf_taylor_top K _ f (m' + 1) hf).trans hm
  rw [← LibResShiftGen.res_shift_gen K n m' (taylor K (K.neg t) f) g hF hM hg t]
  exact det_ext K _ _ _ (fun i k _ _ => (sylv_ceq_f K n _ _ _ (taylor_back K t f) i k).symm)

end LibDerTaylor

#print axioms LibDerTaylor.taylor_ceq
#print axioms LibDerTaylor.der_cons
#print axioms LibDerTaylor.der_addP
#print axioms LibDerTaylor.der_taylor
#print axioms LibDerTaylor.sylv_ceq_f
#print axioms LibDerTaylor.disc_shift
#print axioms LibDerTaylor.taylor_back
#print axioms LibDerTaylor.res_shift_one
