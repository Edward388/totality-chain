/-
  T330 piece 2438. found/Pnp2438 -- the W16 bundle (GoodW r2): no short reduction through the merge skeleton.

  w16_merge joins window 4's two closed pieces. nech_merge (lib/acc/AccNechMerge): a multi-output merge tree t with
  oracle-formula leaves (the McKay-Murray-Williams skeleton of MMW19 Lemma 3.1, composed with a reduction) that
  computes element distinctness on K+1 blocks of w+u bits forces w*K*(K+1) <= TT r t + (K+1). w16
  (lib/acc/AccNechOF): in exponent form the skeleton cost N^(1+4/c) and the refutation window N^(1+eps),
  eps = (2+2k)/c, are incompatible once k >= 1. So if, at base m >= 2, element distinctness has size at least m^(2cE)
  and the skeleton costs at most m^(t + A(c+4)), then the window t + A(c+2+2k) < 2cE is empty for k >= 1: the
  MMW skeleton composed with a reduction cannot be the short reduction the magnification route needs (W16).
    * le_or_lt', pow_pos', pow_mono_exp, pow_lt_succ, pow_cancel, w16_merge.
  CIC dependence: none.
-/
import found.Pnp2437
import lib.acc.AccNechMerge
import lib.Semi

namespace Found.Pnp2438

set_option autoImplicit false

theorem le_or_lt' : forall a b : Nat, a <= b \/ b < a
  | 0, _ => Or.inl (Nat.zero_le _)
  | _ + 1, 0 => Or.inr (Nat.succ_pos _)
  | a + 1, b + 1 => match le_or_lt' a b with
    | Or.inl h => Or.inl (Nat.succ_le_succ h)
    | Or.inr h => Or.inr (Nat.succ_lt_succ h)

theorem pow_pos' (m : Nat) (hm : 1 <= m) : forall b : Nat, 1 <= m ^ b
  | 0 => Nat.le_refl 1
  | b + 1 => Nat.le_trans (pow_pos' m hm b) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hm))

theorem pow_mono_exp (m a : Nat) (hm : 1 <= m) : forall c : Nat, m ^ a <= m ^ (a + c)
  | 0 => Nat.le_refl _
  | c + 1 => Nat.le_trans (pow_mono_exp m a hm c)
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left (m ^ (a + c)) hm))

theorem ar_dbl (P : Nat) : P * 2 = P + P := by lib_nat

theorem pow_lt_succ (m b : Nat) (hm : 2 <= m) : m ^ b < m ^ (b + 1) := by
  have h1 : 1 <= m ^ b := pow_pos' m (Nat.le_trans (Nat.le_succ 1) hm) b
  show m ^ b < m ^ b * m
  refine Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left (m ^ b) hm)
  rw [ar_dbl]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left h1 _)

theorem pow_cancel (m a b : Nat) (hm : 2 <= m) (h : m ^ a <= m ^ b) : a <= b :=
  match le_or_lt' a b with
  | Or.inl x => x
  | Or.inr hb => by
    obtain ⟨c, hc⟩ := Found.Pnp2413.le_split (b + 1) a hb
    have h2 : m ^ (b + 1) <= m ^ a := by
      rw [hc, Nat.add_comm c (b + 1)]
      exact pow_mono_exp m (b + 1) (Nat.le_trans (Nat.le_succ 1) hm) c
    exact absurd (Nat.lt_of_lt_of_le (pow_lt_succ m b hm) (Nat.le_trans h2 h)) (Nat.lt_irrefl _)

theorem w16_merge (K w u : Nat) (hw : 0 < w) (hu : K + 1 <= 2 ^ u) (O : List Bool -> Bool)
    (M : List Bool -> List Bool) (r : Nat) (hr : 1 <= r) (hM : forall v, (M v).length = r)
    (t : LibAccNechMerge.MT) (hg : forall x, LibAccNechMerge.okF O M x t = LibAccNechED.edB K (w + u) x)
    (m A tt c k E : Nat) (hm : 2 <= m) (hk : 1 <= k)
    (hED : m ^ (2 * c * E) <= w * K * (K + 1))
    (hSk : LibAccNechMerge.TT r t + 1 * (K + 1) <= m ^ (tt + A * (c + 4)))
    (hwin : tt + A * (c + 2 + 2 * k) < 2 * c * E) : False :=
  LibAccNechOF.w16 A tt c k E hk
    (pow_cancel m _ _ hm (Nat.le_trans hED (Nat.le_trans
      (LibAccNechMerge.nech_merge K w u hw hu O M r hr hM t hg) hSk))) hwin

end Found.Pnp2438

#print axioms Found.Pnp2438.le_or_lt'
#print axioms Found.Pnp2438.pow_pos'
#print axioms Found.Pnp2438.pow_mono_exp
#print axioms Found.Pnp2438.ar_dbl
#print axioms Found.Pnp2438.pow_lt_succ
#print axioms Found.Pnp2438.pow_cancel
#print axioms Found.Pnp2438.w16_merge
