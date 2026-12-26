/-
  lib/acc/AccIrrMonic.lean — T46 shared library (window-5 request IrrExists, step P5): monic products and cofactors, and
  the polynomial x^N - x (N >= 2) as a monic G0 = xqN N ++ [1] whose class in k[x]/(G) is Y^N - Y.
    cfront, ext_mm, monic_mul      (a ++ [1]) (b ++ [1]) = mm a b ++ [1] with |mm a b| = |a| + |b|
    len_mulR                       |p q| + 1 <= |p| + |q| for q nonempty
    monic_cofactor                 g ++ [1] = (f ++ [1]) c  =>  c = g' ++ [1] with |g'| + |f| = |g|
    xq_class, dv_xq, xq_dv         G | x^N - x  iff  Y^N = Y in k[x]/(G)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccIrrDeg
import lib.acc.AccIrrFactor

namespace LibAccIrrMonic
open DetChain LibRing
open Found.Mot57 (coef Ext ext_trans ext_symm)
open Found.Mot58 (addR scal mulR negR coef_add coef_scal coef_neg mul_congr_l mul_congr_r)
open Found.Mot60 (ZTest PolT mk polRing mk_eq ext_mk mk_val)
open ResEuclid (FieldT topNZ topNZ_none topNZ_some mk_nil_ext)
open PolQuot (Gm qred qRing coef_len len_app1)
open LibAccIrrQ (Dv qred_add qred_pw qred_neg dv_of_qred qred_of_dv)

section
variable {R : Type} (K : CRing R)

/-- the first n coefficients of l. -/
def cfront : Nat → List R → List R
  | 0, _ => []
  | n + 1, [] => K.zero :: cfront n []
  | n + 1, x :: t => x :: cfront n t

theorem len_cfront : ∀ (n : Nat) (l : List R), (cfront K n l).length = n
  | 0, _ => rfl
  | n + 1, [] => congrArg Nat.succ (len_cfront n [])
  | n + 1, _ :: t => congrArg Nat.succ (len_cfront n t)

theorem coef_cfront_lt (u : R) : ∀ (n : Nat) (l : List R) (i : Nat), i < n → coef K (cfront K n l ++ [u]) i = coef K l i
  | 0, _, i, h => absurd h (Nat.not_lt_zero i)
  | _ + 1, [], 0, _ => rfl
  | n + 1, [], i + 1, h => coef_cfront_lt u n [] i (Nat.lt_of_succ_lt_succ h)
  | _ + 1, _ :: _, 0, _ => rfl
  | n + 1, _ :: t, i + 1, h => coef_cfront_lt u n t i (Nat.lt_of_succ_lt_succ h)

theorem coef_cfront_eq (u : R) (n : Nat) (l : List R) : coef K (cfront K n l ++ [u]) n = u := by
  have t := PolQuot.coef_app_len K u (cfront K n l)
  rw [len_cfront] at t
  exact t

theorem coef_cfront_gt (u : R) (n : Nat) (l : List R) (i : Nat) (h : n < i) : coef K (cfront K n l ++ [u]) i = K.zero :=
  coef_len K _ _ (by rw [len_app1, len_cfront]; exact h)

theorem len_mulR : ∀ (p q : List R), 1 ≤ q.length → (mulR K p q).length + 1 ≤ p.length + q.length
  | [], q, hq => by
    show 0 + 1 ≤ 0 + q.length
    rw [Nat.zero_add, Nat.zero_add]
    exact hq
  | x :: p, q, hq => by
    show (addR K (scal K x q) (K.zero :: mulR K p q)).length + 1 ≤ p.length + 1 + q.length
    have t1 : (scal K x q).length ≤ p.length + q.length := by
      rw [LibAccIrrB.len_scal]; exact Nat.le_add_left _ _
    have t2 : (K.zero :: mulR K p q).length ≤ p.length + q.length := len_mulR p q hq
    have t := PolQuot.len_addR_le K (p.length + q.length) _ _ t1 t2
    have e : p.length + q.length + 1 = p.length + 1 + q.length := by lib_nat
    rw [← e]
    exact Nat.succ_le_succ t

/-- the lower coefficients of the product of two monic polynomials. -/
def mm (a b : List R) : List R := cfront K (a.length + b.length) (mulR K (a ++ [K.one]) (b ++ [K.one]))

theorem len_mm (a b : List R) : (mm K a b).length = a.length + b.length := len_cfront K _ _

theorem ext_mm (a b : List R) : Ext K (mm K a b ++ [K.one]) (mulR K (a ++ [K.one]) (b ++ [K.one])) := fun i => by
  cases Nat.lt_or_ge i (a.length + b.length) with
  | inl hl => exact coef_cfront_lt K K.one _ _ i hl
  | inr hg =>
    cases Nat.eq_or_lt_of_le hg with
    | inl he =>
      rw [← he]
      show coef K (cfront K (a.length + b.length) (mulR K (a ++ [K.one]) (b ++ [K.one])) ++ [K.one]) (a.length + b.length)
        = coef K (mulR K (a ++ [K.one]) (b ++ [K.one])) (a.length + b.length)
      rw [coef_cfront_eq, Nat.add_comm a.length b.length, ResField.coef_topg K b K.one K.one a]
      lib_ring
    | inr hlt =>
      show coef K (cfront K (a.length + b.length) (mulR K (a ++ [K.one]) (b ++ [K.one])) ++ [K.one]) i
        = coef K (mulR K (a ++ [K.one]) (b ++ [K.one])) i
      rw [coef_cfront_gt K K.one _ _ i hlt]
      have t := len_mulR K (a ++ [K.one]) (b ++ [K.one]) (by rw [len_app1]; exact Nat.succ_le_succ (Nat.zero_le _))
      rw [len_app1, len_app1] at t
      have t2 : (mulR K (a ++ [K.one]) (b ++ [K.one])).length ≤ a.length + b.length + 1 := by
        have e : a.length + 1 + (b.length + 1) = a.length + b.length + 1 + 1 := by lib_nat
        rw [e] at t
        exact Nat.le_of_succ_le_succ t
      exact (coef_len K _ i (Nat.le_trans t2 hlt)).symm

/-- x^M as zeros then 1. -/
def zl : Nat → List R
  | 0 => []
  | M + 1 => K.zero :: zl M

theorem zl_mono : ∀ M, zl K M ++ [K.one] = LibAccIrrDeg.mono K M
  | 0 => rfl
  | M + 1 => congrArg (K.zero :: ·) (zl_mono M)

theorem len_zl : ∀ M, (zl K M).length = M
  | 0 => rfl
  | M + 1 => congrArg Nat.succ (len_zl M)

/-- the lower coefficients of x^N - x (N >= 2). -/
def xqN : Nat → List R
  | 0 => []
  | 1 => []
  | M + 2 => K.zero :: K.neg K.one :: zl K M

theorem len_xq (M : Nat) : (xqN K (M + 2)).length = M + 2 := by
  show (zl K M).length + 1 + 1 = M + 2
  rw [len_zl]

theorem ext_nil0 : Ext K [] [K.zero] := fun i => by
  cases i with
  | zero => rfl
  | succ _ => rfl

theorem ext_neg1 (Z : ZTest K) : Ext K (negR K (mk K Z [K.one]).1) [K.neg K.one] := fun i => by
  rw [coef_neg, ext_mk K Z [K.one] i]
  cases i with
  | zero => rfl
  | succ j => show K.neg (coef K [] j) = coef K [] j; show K.neg K.zero = K.zero; lib_ring

end

section
variable {R : Type} (K : CRing R) (F : FieldT K)

theorem monic_mul (a b : List R) : Gm K F (mm K a b) = (polRing K F.Z).mul (Gm K F a) (Gm K F b) := by
  show mk K F.Z (mm K a b ++ [K.one]) = (polRing K F.Z).mul (mk K F.Z (a ++ [K.one])) (mk K F.Z (b ++ [K.one]))
  rw [mk_eq K F.Z _ _ (ext_mm K a b), HenselDeg.mk_mul]

/-- **the cofactor of a monic divisor of a monic polynomial is monic.** -/
theorem monic_cofactor (h10 : F.Z.isZ K.one = false) (f g : List R) (c : PolT K F.Z)
    (hc : Gm K F g = (polRing K F.Z).mul (Gm K F f) c) :
    Exists fun g' : List R => g'.length + f.length = g.length ∧ c = Gm K F g' := by
  have hG : (Gm K F g).1 = g ++ [K.one] := LibAccIrrB.trim_app K F K.one h10 g
  have hc' : (polRing K F.Z).mul c (Gm K F f) = Gm K F g := by
    rw [hc]; generalize Gm K F f = G; lib_ring
  cases ht : topNZ K F c.1 with
  | none =>
    have c0 : c = (polRing K F.Z).zero := (mk_val K F.Z c).symm.trans (mk_nil_ext K F c.1 (topNZ_none K F c.1 ht))
    rw [c0] at hc
    have z : (polRing K F.Z).mul (Gm K F f) (polRing K F.Z).zero = (polRing K F.Z).zero := by
      generalize Gm K F f = G; lib_ring
    rw [z] at hc
    have e0 : (Gm K F g).1 = ([] : List R) := congrArg Subtype.val hc
    rw [hG] at e0
    have := congrArg List.length e0
    rw [len_app1] at this
    exact Nat.noConfusion this
  | some bc =>
    have hS := topNZ_some K F c.1 bc ht
    have hd := LibAccIrrQ.deg_lt K F f c (Gm K F g) hc' bc ht
    rw [hG, len_app1] at hd
    have e1 : Ext K (g ++ [K.one]) (mulR K (bc.1 ++ [bc.2]) (f ++ [K.one])) := by
      rw [← hG, ← hc']
      exact ext_trans K _ _ _ (ext_mk K F.Z _)
        (ext_trans K _ _ _ (mul_congr_r K _ _ (ext_mk K F.Z (f ++ [K.one])) c.1)
          (mul_congr_l K (f ++ [K.one]) c.1 _ hS.2.1))
    have hle : f.length + bc.1.length ≤ g.length := Nat.le_of_lt_succ hd
    have heq : f.length + bc.1.length = g.length := by
      cases Nat.eq_or_lt_of_le hle with
      | inl e => exact e
      | inr hlt =>
        have t := e1 g.length
        rw [PolQuot.coef_app_len] at t
        have tl := len_mulR K (bc.1 ++ [bc.2]) (f ++ [K.one]) (by rw [len_app1]; exact Nat.succ_le_succ (Nat.zero_le _))
        rw [len_app1, len_app1] at tl
        have tl2 : (mulR K (bc.1 ++ [bc.2]) (f ++ [K.one])).length ≤ g.length := by
          have e : bc.1.length + 1 + (f.length + 1) = f.length + bc.1.length + 1 + 1 := by lib_nat
          rw [e] at tl
          exact Nat.le_trans (Nat.le_of_succ_le_succ tl) hlt
        rw [coef_len K _ _ tl2] at t
        have c1 : F.Z.isZ K.one = true := by rw [t]; exact F.Z.zero
        rw [c1] at h10
        exact nomatch h10
    have t := e1 (f.length + bc.1.length)
    rw [ResField.coef_topg K f K.one bc.2 bc.1, heq, PolQuot.coef_app_len] at t
    have hb2 : bc.2 = K.one := by
      have t2 : K.mul bc.2 K.one = bc.2 := by generalize bc.2 = u; lib_ring
      exact t2.symm.trans t.symm
    refine ⟨bc.1, ?_, ?_⟩
    · rw [← heq]; exact Nat.add_comm _ _
    · have e2 := hS.2.1
      rw [hb2] at e2
      exact (mk_val K F.Z c).symm.trans (mk_eq K F.Z _ _ e2)

variable (h : List R)

theorem mk_zero1 : mk K F.Z [K.zero] = (polRing K F.Z).zero :=
  (mk_eq K F.Z _ _ (ext_symm K _ _ (ext_nil0 K))).trans (Subtype.ext rfl)

theorem mk_mono : ∀ M, mk K F.Z (LibAccIrrDeg.mono K M) = pw (polRing K F.Z) (mk K F.Z [K.zero, K.one]) M
  | 0 => rfl
  | M + 1 => by
    show mk K F.Z (K.zero :: LibAccIrrDeg.mono K M) = (polRing K F.Z).mul (pw (polRing K F.Z) (mk K F.Z [K.zero, K.one]) M) (mk K F.Z [K.zero, K.one])
    rw [LibAccIrrFix.mk_cons K F.Z, mk_zero1 K F, mk_mono M]
    generalize pw (polRing K F.Z) (mk K F.Z [K.zero, K.one]) M = u
    generalize mk K F.Z [K.zero, K.one] = X
    lib_ring

theorem gm_xq (M : Nat) : Gm K F (xqN K (M + 2))
    = (polRing K F.Z).add (pw (polRing K F.Z) (mk K F.Z [K.zero, K.one]) (M + 2)) ((polRing K F.Z).neg (mk K F.Z [K.zero, K.one])) := by
  show mk K F.Z (K.zero :: K.neg K.one :: (zl K M ++ [K.one])) = _
  rw [zl_mono, LibAccIrrFix.mk_cons K F.Z K.zero (K.neg K.one :: LibAccIrrDeg.mono K M),
    LibAccIrrFix.mk_cons K F.Z (K.neg K.one) (LibAccIrrDeg.mono K M), mk_zero1 K F, mk_mono K F M,
    mk_eq K F.Z [K.neg K.one] _ (ext_symm K _ _ (ext_neg1 K F.Z))]
  show (polRing K F.Z).add (polRing K F.Z).zero ((polRing K F.Z).mul (mk K F.Z [K.zero, K.one])
      ((polRing K F.Z).add ((polRing K F.Z).neg (polRing K F.Z).one)
        ((polRing K F.Z).mul (mk K F.Z [K.zero, K.one]) (pw (polRing K F.Z) (mk K F.Z [K.zero, K.one]) M))))
    = (polRing K F.Z).add ((polRing K F.Z).mul ((polRing K F.Z).mul (pw (polRing K F.Z) (mk K F.Z [K.zero, K.one]) M)
        (mk K F.Z [K.zero, K.one])) (mk K F.Z [K.zero, K.one])) ((polRing K F.Z).neg (mk K F.Z [K.zero, K.one]))
  generalize pw (polRing K F.Z) (mk K F.Z [K.zero, K.one]) M = u
  generalize mk K F.Z [K.zero, K.one] = X
  lib_ring

/-- the class of x^N - x is Y^N - Y. -/
theorem xq_class (M : Nat) : qred K F h (Gm K F (xqN K (M + 2)))
    = (qRing K F h).add (pw (qRing K F h) (qred K F h (mk K F.Z [K.zero, K.one])) (M + 2))
      ((qRing K F h).neg (qred K F h (mk K F.Z [K.zero, K.one]))) := by
  rw [gm_xq, qred_add, qred_pw, qred_neg]

/-- **Y^N = Y  =>  G | x^N - x.** -/
theorem dv_xq (M : Nat) (hY : pw (qRing K F h) (qred K F h (mk K F.Z [K.zero, K.one])) (M + 2) = qred K F h (mk K F.Z [K.zero, K.one])) :
    Dv K F (Gm K F h) (Gm K F (xqN K (M + 2))) := by
  refine dv_of_qred K F h _ ?_
  rw [xq_class, hY]
  generalize qred K F h (mk K F.Z [K.zero, K.one]) = y
  lib_ring

/-- **G | x^N - x  =>  Y^N = Y.** -/
theorem xq_dv (M : Nat) (hd : Dv K F (Gm K F h) (Gm K F (xqN K (M + 2)))) :
    pw (qRing K F h) (qred K F h (mk K F.Z [K.zero, K.one])) (M + 2) = qred K F h (mk K F.Z [K.zero, K.one]) := by
  have e := qred_of_dv K F h _ hd
  rw [xq_class] at e
  generalize pw (qRing K F h) (qred K F h (mk K F.Z [K.zero, K.one])) (M + 2) = a at e ⊢
  generalize qred K F h (mk K F.Z [K.zero, K.one]) = y at e ⊢
  calc a = (qRing K F h).add ((qRing K F h).add a ((qRing K F h).neg y)) y := by lib_ring
    _ = (qRing K F h).add (qRing K F h).zero y := by rw [e]
    _ = y := by lib_ring

end

end LibAccIrrMonic

#print axioms LibAccIrrMonic.len_cfront
#print axioms LibAccIrrMonic.coef_cfront_lt
#print axioms LibAccIrrMonic.coef_cfront_eq
#print axioms LibAccIrrMonic.coef_cfront_gt
#print axioms LibAccIrrMonic.len_mulR
#print axioms LibAccIrrMonic.len_mm
#print axioms LibAccIrrMonic.ext_mm
#print axioms LibAccIrrMonic.zl_mono
#print axioms LibAccIrrMonic.len_zl
#print axioms LibAccIrrMonic.len_xq
#print axioms LibAccIrrMonic.ext_nil0
#print axioms LibAccIrrMonic.ext_neg1
#print axioms LibAccIrrMonic.monic_mul
#print axioms LibAccIrrMonic.monic_cofactor
#print axioms LibAccIrrMonic.mk_zero1
#print axioms LibAccIrrMonic.mk_mono
#print axioms LibAccIrrMonic.gm_xq
#print axioms LibAccIrrMonic.xq_class
#print axioms LibAccIrrMonic.dv_xq
#print axioms LibAccIrrMonic.xq_dv
