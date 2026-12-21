/-
  T330 piece 2313. found/Pnp2313 -- Batcher's merge sorts two sorted 0-1 lists (cell 3, (S1') (ii): the 0-1 case).

  A sorted 0-1 list is blk z w (z zeros, then w ones). The even and odd parts of a sorted 0-1 list of even length are
  sorted 0-1 lists (evn_ee, odd_ee, evn_oo, odd_oo); after merging both parts the zeros of the even part exceed those
  of the odd part by 0, 1 or 2, and the last comparator layer cmp puts the interleaving in order (cmp_d0, cmp_d0z,
  cmp_d1, cmp_d2). So for lists of length 2^k, mrg k (blk za wa) (blk zb wb) = blk (za + zb) (wa + wb) (mrg_blk).
    * rep, blk, ones_cmp, cmp_d0, cmp_d1, cmp_d2, evn_ee, odd_ee, evn_oo, odd_oo, half_eq, not_even_odd, parity,
      pow_two, one_cases, mrg_blk.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2311
import lib.Semi

namespace Found.Pnp2313

set_option autoImplicit false

open Found.Pnp2311 (mn mx evn odd cmp mrg)

def rep (v : Nat) : Nat -> List Nat
  | 0 => []
  | n + 1 => v :: rep v n

def blk (z w : Nat) : List Nat := rep 0 z ++ rep 1 w

theorem dbl (n : Nat) : (n + 1) + (n + 1) = (n + n) + 2 := by lib_nat

theorem ones_cmp : forall n : Nat, cmp (rep 1 (n + 1)) (rep 1 n) = rep 1 (n + n + 1)
  | 0 => rfl
  | n + 1 => by
    show 1 :: 1 :: cmp (rep 1 (n + 1)) (rep 1 n) = rep 1 ((n + 1) + (n + 1) + 1)
    rw [ones_cmp n, dbl]
    rfl

theorem rep_ones_dbl (w : Nat) : rep 1 ((w + 1) + (w + 1)) = 1 :: rep 1 (w + w + 1) := by
  rw [dbl]
  rfl

/-- d = 0, at least one zero. -/
theorem cmp_d0 (w : Nat) : forall q : Nat, cmp (blk (q + 1) w) (blk q w) = blk (q + q + 1) (w + w)
  | 0 => by
    cases w with
    | zero => rfl
    | succ w =>
      show 0 :: 1 :: cmp (rep 1 (w + 1)) (rep 1 w) = 0 :: rep 1 ((w + 1) + (w + 1))
      rw [ones_cmp, rep_ones_dbl]
  | q + 1 => by
    show 0 :: 0 :: cmp (blk (q + 1) w) (blk q w) = blk ((q + 1) + (q + 1) + 1) (w + w)
    rw [cmp_d0 w q, show (q + 1) + (q + 1) + 1 = (q + q + 1) + 2 by lib_nat]
    rfl

/-- d = 0, no zeros. -/
theorem cmp_d0z (w : Nat) : (1 :: cmp (rep 1 (w + 1)) (rep 1 w)) = blk 0 ((w + 1) + (w + 1)) := by
  rw [ones_cmp]
  show 1 :: rep 1 (w + w + 1) = rep 1 ((w + 1) + (w + 1))
  rw [rep_ones_dbl]

/-- d = 1. -/
theorem cmp_d1 (w : Nat) : forall z : Nat, cmp (blk z (w + 1)) (blk z w) = blk (z + z) (w + w + 1)
  | 0 => ones_cmp w
  | z + 1 => by
    show 0 :: 0 :: cmp (blk z (w + 1)) (blk z w) = blk ((z + 1) + (z + 1)) (w + w + 1)
    rw [cmp_d1 w z, dbl]
    rfl

/-- d = 2. -/
theorem cmp_d2 (w : Nat) : forall z : Nat, cmp (blk z (w + 2)) (blk (z + 1) w) = blk (z + z + 1) (w + w + 2)
  | 0 => by
    show 0 :: 1 :: cmp (rep 1 (w + 1)) (rep 1 w) = 0 :: rep 1 (w + w + 2)
    rw [ones_cmp]
    rfl
  | z + 1 => by
    show 0 :: 0 :: cmp (blk z (w + 2)) (blk (z + 1) w) = blk ((z + 1) + (z + 1) + 1) (w + w + 2)
    rw [cmp_d2 w z, show (z + 1) + (z + 1) + 1 = (z + z + 1) + 2 by lib_nat]
    rfl

theorem evn_ones : forall r : Nat, evn (rep 1 (r + r)) = rep 1 r
  | 0 => rfl
  | r + 1 => by
    rw [dbl]
    show 1 :: evn (rep 1 (r + r)) = rep 1 (r + 1)
    rw [evn_ones r]
    rfl

theorem odd_ones : forall r : Nat, odd (rep 1 (r + r)) = rep 1 r
  | 0 => rfl
  | r + 1 => by
    rw [dbl]
    show 1 :: odd (rep 1 (r + r)) = rep 1 (r + 1)
    rw [odd_ones r]
    rfl

theorem evn_ee (r : Nat) : forall q : Nat, evn (blk (q + q) (r + r)) = blk q r
  | 0 => evn_ones r
  | q + 1 => by
    rw [dbl]
    show 0 :: evn (blk (q + q) (r + r)) = blk (q + 1) r
    rw [evn_ee r q]
    rfl

theorem odd_ee (r : Nat) : forall q : Nat, odd (blk (q + q) (r + r)) = blk q r
  | 0 => odd_ones r
  | q + 1 => by
    rw [dbl]
    show 0 :: odd (blk (q + q) (r + r)) = blk (q + 1) r
    rw [odd_ee r q]
    rfl

theorem evn_oo (r : Nat) : forall q : Nat, evn (blk (q + q + 1) (r + r + 1)) = blk (q + 1) r
  | 0 => by
    show 0 :: evn (rep 1 (r + r)) = blk 1 r
    rw [evn_ones]
    rfl
  | q + 1 => by
    rw [show (q + 1) + (q + 1) + 1 = (q + q + 1) + 2 by lib_nat]
    show 0 :: evn (blk (q + q + 1) (r + r + 1)) = blk (q + 2) r
    rw [evn_oo r q]
    rfl

theorem odd_oo (r : Nat) : forall q : Nat, odd (blk (q + q + 1) (r + r + 1)) = blk q (r + 1)
  | 0 => by
    show 1 :: odd (rep 1 (r + r)) = blk 0 (r + 1)
    rw [odd_ones]
    rfl
  | q + 1 => by
    rw [show (q + 1) + (q + 1) + 1 = (q + q + 1) + 2 by lib_nat]
    show 0 :: odd (blk (q + q + 1) (r + r + 1)) = blk (q + 1) (r + 1)
    rw [odd_oo r q]
    rfl

theorem half_eq : forall a b : Nat, a + a = b + b -> a = b
  | 0, 0, _ => rfl
  | 0, b + 1, h => by rw [dbl] at h; cases h
  | a + 1, 0, h => by rw [dbl] at h; cases h
  | a + 1, b + 1, h => by
    rw [dbl, dbl] at h
    exact congrArg Nat.succ (half_eq a b (Nat.succ.inj (Nat.succ.inj h)))

theorem not_even_odd : forall a b : Nat, a + a = b + b + 1 -> False
  | 0, 0, h => by cases h
  | 0, b + 1, h => by cases h
  | a + 1, 0, h => by
    rw [dbl] at h
    cases Nat.succ.inj h
  | a + 1, b + 1, h => by
    rw [dbl, show (b + 1) + (b + 1) + 1 = (b + b + 1) + 2 by lib_nat] at h
    exact not_even_odd a b (Nat.succ.inj (Nat.succ.inj h))

theorem parity : forall n : Nat, Exists fun q => n = q + q \/ n = q + q + 1
  | 0 => Exists.intro 0 (Or.inl rfl)
  | n + 1 => match parity n with
    | Exists.intro q (Or.inl h) => Exists.intro q (Or.inr (by rw [h]))
    | Exists.intro q (Or.inr h) => Exists.intro (q + 1) (Or.inl (by rw [h, dbl]))

theorem pow_two (k : Nat) : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
  show 2 ^ k * 2 = 2 ^ k + 2 ^ k
  rw [Nat.mul_succ, Nat.mul_one]

theorem one_cases (z w : Nat) (h : z + w = 1) : (z = 0 /\ w = 1) \/ (z = 1 /\ w = 0) := by
  cases z with
  | zero => exact Or.inl (And.intro rfl (by rw [Nat.zero_add] at h; exact h))
  | succ z =>
    cases z with
    | zero =>
      cases w with
      | zero => exact Or.inr (And.intro rfl rfl)
      | succ w => exact Nat.noConfusion ((Nat.succ_add _ _).symm.trans (Nat.succ.inj h))
    | succ z =>
      rw [Nat.succ_add] at h
      exact Nat.noConfusion ((Nat.succ_add _ _).symm.trans (Nat.succ.inj h))

def fin (E O : List Nat) : List Nat := match E with
  | [] => O
  | e :: es => e :: cmp O es

theorem mrg_succ (k : Nat) (a b : List Nat) : mrg (k + 1) a b = fin (mrg k (evn a) (evn b)) (mrg k (odd a) (odd b)) := rfl

theorem fin_d0 (w : Nat) : forall z : Nat, fin (blk z w) (blk z w) = blk (z + z) (w + w)
  | 0 => by
    cases w with
    | zero => rfl
    | succ w => exact cmp_d0z w
  | z + 1 => by
    show 0 :: cmp (blk (z + 1) w) (blk z w) = blk ((z + 1) + (z + 1)) (w + w)
    rw [cmp_d0, dbl]
    rfl

theorem fin_d1 (z w : Nat) : fin (blk (z + 1) w) (blk z (w + 1)) = blk (z + z + 1) (w + w + 1) := by
  show 0 :: cmp (blk z (w + 1)) (blk z w) = blk (z + z + 1) (w + w + 1)
  rw [cmp_d1]
  rfl

theorem fin_d2 (z w : Nat) : fin (blk (z + 2) w) (blk z (w + 2)) = blk (z + z + 2) (w + w + 2) := by
  show 0 :: cmp (blk z (w + 2)) (blk (z + 1) w) = blk (z + z + 2) (w + w + 2)
  rw [cmp_d2]
  rfl

theorem shape (M z w : Nat) (h : z + w = M + M) : Exists fun q => Exists fun r =>
    (z = q + q /\ w = r + r /\ q + r = M) \/ (z = q + q + 1 /\ w = r + r + 1 /\ q + r + 1 = M) := by
  have ⟨q, hq⟩ := parity z
  have ⟨r, hr⟩ := parity w
  refine Exists.intro q (Exists.intro r ?_)
  cases hq with
  | inl hq =>
    cases hr with
    | inl hr =>
      subst hq; subst hr
      refine Or.inl (And.intro rfl (And.intro rfl (half_eq _ _ ?_)))
      rw [<- h]; lib_nat
    | inr hr =>
      subst hq; subst hr
      exact (not_even_odd M (q + r) (by rw [<- h]; lib_nat)).elim
  | inr hq =>
    cases hr with
    | inl hr =>
      subst hq; subst hr
      exact (not_even_odd M (q + r) (by rw [<- h]; lib_nat)).elim
    | inr hr =>
      subst hq; subst hr
      refine Or.inr (And.intro rfl (And.intro rfl (half_eq _ _ ?_)))
      rw [<- h]; lib_nat

theorem mrg_blk : forall (k za wa zb wb : Nat), za + wa = 2 ^ k -> zb + wb = 2 ^ k ->
    mrg k (blk za wa) (blk zb wb) = blk (za + zb) (wa + wb)
  | 0, za, wa, zb, wb, ha, hb => by
    cases one_cases za wa ha with
    | inl h1 =>
      rw [h1.1, h1.2]
      cases one_cases zb wb hb with
      | inl h2 => rw [h2.1, h2.2]; rfl
      | inr h2 => rw [h2.1, h2.2]; rfl
    | inr h1 =>
      rw [h1.1, h1.2]
      cases one_cases zb wb hb with
      | inl h2 => rw [h2.1, h2.2]; rfl
      | inr h2 => rw [h2.1, h2.2]; rfl
  | k + 1, za, wa, zb, wb, ha, hb => by
    rw [pow_two] at ha hb
    have ⟨qa, ra, sa⟩ := shape (2 ^ k) za wa ha
    have ⟨qb, rb, sb⟩ := shape (2 ^ k) zb wb hb
    rw [mrg_succ]
    cases sa with
    | inl sa =>
      have ⟨e1, e2, la⟩ := sa
      subst e1; subst e2
      rw [evn_ee, odd_ee]
      cases sb with
      | inl sb =>
        have ⟨e3, e4, lb⟩ := sb
        subst e3; subst e4
        rw [evn_ee, odd_ee, mrg_blk k qa ra qb rb la lb, fin_d0,
          show qa + qa + (qb + qb) = (qa + qb) + (qa + qb) by lib_nat,
          show ra + ra + (rb + rb) = (ra + rb) + (ra + rb) by lib_nat]
      | inr sb =>
        have ⟨e3, e4, lb⟩ := sb
        subst e3; subst e4
        rw [evn_oo, odd_oo,
          mrg_blk k qa ra (qb + 1) rb la (by rw [show qb + 1 + rb = qb + rb + 1 by lib_nat]; exact lb),
          mrg_blk k qa ra qb (rb + 1) la lb,
          show qa + (qb + 1) = (qa + qb) + 1 by lib_nat, show ra + (rb + 1) = (ra + rb) + 1 by lib_nat, fin_d1,
          show qa + qa + (qb + qb + 1) = (qa + qb) + (qa + qb) + 1 by lib_nat,
          show ra + ra + (rb + rb + 1) = (ra + rb) + (ra + rb) + 1 by lib_nat]
    | inr sa =>
      have ⟨e1, e2, la⟩ := sa
      subst e1; subst e2
      have la' : qa + 1 + ra = 2 ^ k := by rw [show qa + 1 + ra = qa + ra + 1 by lib_nat]; exact la
      rw [evn_oo, odd_oo]
      cases sb with
      | inl sb =>
        have ⟨e3, e4, lb⟩ := sb
        subst e3; subst e4
        rw [evn_ee, odd_ee, mrg_blk k (qa + 1) ra qb rb la' lb, mrg_blk k qa (ra + 1) qb rb la lb,
          show qa + 1 + qb = (qa + qb) + 1 by lib_nat, show ra + 1 + rb = (ra + rb) + 1 by lib_nat, fin_d1,
          show qa + qa + 1 + (qb + qb) = (qa + qb) + (qa + qb) + 1 by lib_nat,
          show ra + ra + 1 + (rb + rb) = (ra + rb) + (ra + rb) + 1 by lib_nat]
      | inr sb =>
        have ⟨e3, e4, lb⟩ := sb
        subst e3; subst e4
        have lb' : qb + 1 + rb = 2 ^ k := by rw [show qb + 1 + rb = qb + rb + 1 by lib_nat]; exact lb
        rw [evn_oo, odd_oo, mrg_blk k (qa + 1) ra (qb + 1) rb la' lb', mrg_blk k qa (ra + 1) qb (rb + 1) la lb,
          show qa + 1 + (qb + 1) = (qa + qb) + 2 by lib_nat, show ra + 1 + (rb + 1) = (ra + rb) + 2 by lib_nat, fin_d2,
          show qa + qa + 1 + (qb + qb + 1) = (qa + qb) + (qa + qb) + 2 by lib_nat,
          show ra + ra + 1 + (rb + rb + 1) = (ra + rb) + (ra + rb) + 2 by lib_nat]

end Found.Pnp2313
#print axioms Found.Pnp2313.rep
#print axioms Found.Pnp2313.blk
#print axioms Found.Pnp2313.dbl
#print axioms Found.Pnp2313.ones_cmp
#print axioms Found.Pnp2313.rep_ones_dbl
#print axioms Found.Pnp2313.cmp_d0
#print axioms Found.Pnp2313.cmp_d0z
#print axioms Found.Pnp2313.cmp_d1
#print axioms Found.Pnp2313.cmp_d2
#print axioms Found.Pnp2313.evn_ones
#print axioms Found.Pnp2313.odd_ones
#print axioms Found.Pnp2313.evn_ee
#print axioms Found.Pnp2313.odd_ee
#print axioms Found.Pnp2313.evn_oo
#print axioms Found.Pnp2313.odd_oo
#print axioms Found.Pnp2313.half_eq
#print axioms Found.Pnp2313.not_even_odd
#print axioms Found.Pnp2313.parity
#print axioms Found.Pnp2313.pow_two
#print axioms Found.Pnp2313.one_cases
#print axioms Found.Pnp2313.fin
#print axioms Found.Pnp2313.mrg_succ
#print axioms Found.Pnp2313.fin_d0
#print axioms Found.Pnp2313.fin_d1
#print axioms Found.Pnp2313.fin_d2
#print axioms Found.Pnp2313.shape
#print axioms Found.Pnp2313.mrg_blk
