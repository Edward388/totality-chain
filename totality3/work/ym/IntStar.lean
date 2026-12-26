/-
  ym/IntStar — T45, CL1-b3, step 4b, route 3: the product Haar integral of SU(2) does not change when every link U is replaced by U*,
  stated with values at configurations of rational unit quaternions.
    st         the conjugate quaternion in coordinates
    mom_st     one link
    int_star   **if F at the conjugate of every unit configuration equals F' at the configuration, then ∫ F = ∫ F'**
    lq_lo, lq_hi   the link quaternions of a configuration made of two blocks
  Lean 4 core only, no axioms.
-/
import ym.LeftInv
import ym.UnitAct
import ym.BgPlaq

namespace IntStar

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.PartH Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LeftInv
open Open.YangMillsC.HaarScale Open.YangMillsC.GaussRotS GaussQuat TwistGap UnitAct

/-- the matrix diag(1, −1, −1, −1) -/
def Dg : Nat → Nat → Q
  | 0, 0 => ratR.one | 0, 1 => ratR.zero | 0, 2 => ratR.zero | 0, 3 => ratR.zero
  | 1, 0 => ratR.zero | 1, 1 => ratR.neg ratR.one | 1, 2 => ratR.zero | 1, 3 => ratR.zero
  | 2, 0 => ratR.zero | 2, 1 => ratR.zero | 2, 2 => ratR.neg ratR.one | 2, 3 => ratR.zero
  | 3, 0 => ratR.zero | 3, 1 => ratR.zero | 3, 2 => ratR.zero | 3, 3 => ratR.neg ratR.one
  | _, _ => ratR.zero

theorem dg_orth : OrthS ratR 4 Dg ratR.one := by
  intro i l hi hl
  rw [sum4]
  rcases lt4 i hi with h | h | h | h <;> rcases lt4 l hl with g | g | g | g <;> subst h <;> subst g <;>
    first
      | (rw [if_pos rfl]; simp only [Dg]; lib_ring)
      | (rw [if_neg (by decide)]; simp only [Dg]; lib_ring)

/-- the conjugate quaternion -/
def st (ρ : Nat → Q) : Nat → Q := fun k => evP ρ (Lsub Dg k)

theorem st_val (ρ : Nat → Q) (k : Nat) : st ρ k = ratR.add (ratR.mul (Dg k 0) (ρ 0)) (ratR.add (ratR.mul (Dg k 1) (ρ 1)) (ratR.add (ratR.mul (Dg k 2) (ρ 2)) (ratR.mul (Dg k 3) (ρ 3)))) := by
  show ratR.add (ratR.mul (Dg k 0) (ratR.mul (ρ 0) ratR.one)) (ratR.add (ratR.mul (Dg k 1) (ratR.mul (ρ 1) ratR.one)) (ratR.add (ratR.mul (Dg k 2) (ratR.mul (ρ 2) ratR.one)) (ratR.add (ratR.mul (Dg k 3) (ratR.mul (ρ 3) ratR.one)) ratR.zero))) = _
  lib_ring

theorem st0 (ρ : Nat → Q) : st ρ 0 = ρ 0 := (st_val ρ 0).trans (by
  show ratR.add (ratR.mul ratR.one (ρ 0)) (ratR.add (ratR.mul ratR.zero (ρ 1)) (ratR.add (ratR.mul ratR.zero (ρ 2)) (ratR.mul ratR.zero (ρ 3)))) = _
  lib_ring)

theorem st1 (ρ : Nat → Q) : st ρ 1 = ratR.neg (ρ 1) := (st_val ρ 1).trans (by
  show ratR.add (ratR.mul ratR.zero (ρ 0)) (ratR.add (ratR.mul (ratR.neg ratR.one) (ρ 1)) (ratR.add (ratR.mul ratR.zero (ρ 2)) (ratR.mul ratR.zero (ρ 3)))) = _
  lib_ring)

theorem st2 (ρ : Nat → Q) : st ρ 2 = ratR.neg (ρ 2) := (st_val ρ 2).trans (by
  show ratR.add (ratR.mul ratR.zero (ρ 0)) (ratR.add (ratR.mul ratR.zero (ρ 1)) (ratR.add (ratR.mul (ratR.neg ratR.one) (ρ 2)) (ratR.mul ratR.zero (ρ 3)))) = _
  lib_ring)

theorem st3 (ρ : Nat → Q) : st ρ 3 = ratR.neg (ρ 3) := (st_val ρ 3).trans (by
  show ratR.add (ratR.mul ratR.zero (ρ 0)) (ratR.add (ratR.mul ratR.zero (ρ 1)) (ratR.add (ratR.mul ratR.zero (ρ 2)) (ratR.mul (ratR.neg ratR.one) (ρ 3)))) = _
  lib_ring)

theorem st_un (ρ : Nat → Q) (h : n4 ρ = ratR.one) : n4 (st ρ) = ratR.one := by
  rw [← h]
  unfold n4
  rw [st0, st1, st2, st3]
  lib_ring

theorem mom_st (P P' : MP) (hP : MPIdent.VarsLt 4 P) (hP' : MPIdent.VarsLt 4 P') (h : ∀ ρ, n4 ρ = ratR.one → evP (st ρ) P = evP ρ P') : momP P = momP P' := by
  rw [← ((momP_subst Dg ratR.one dg_orth P hP).trans (sumW_one P))]
  refine mom_unit _ _ (MPIdent.vl_subst (fun k => HaarInv.vl_L _ k) P) hP' (fun ρ hρ => ?_)
  rw [evP_subst]
  exact h ρ hρ

theorem int_st : ∀ (n : Nat) (F F' : MP), (∀ rs : List (Nat → Q), rs.length = n → UL rs → evC SU2.N F (cf (rs.map st)) = evC SU2.N F' (cf rs)) →
    integN SU2 haarSU2 n F = integN SU2 haarSU2 n F'
  | 0, F, F', h => by
    rw [integN_zeroC, integN_zeroC]
    exact h [] rfl (fun _ k => nomatch k)
  | n + 1, F, F', h => by
    rw [integN_succ, integN_succ]
    refine int_st n (partC SU2 haarSU2 F) (partC SU2 haarSU2 F') (fun rs hl hu => ?_)
    rw [ev_partC SU2 haarSU2 HaarOKSU2.haar_ok, ev_partC SU2 haarSU2 HaarOKSU2.haar_ok]
    refine mom_st (subst quatSub (specH SU2.N (restV SU2 (cf (rs.map st))) F)) (subst quatSub (specH SU2.N (restV SU2 (cf rs)) F'))
      (MPIdent.vl_subst MPIdent.vl_quat _) (MPIdent.vl_subst MPIdent.vl_quat _) (fun ρ hρ => ?_)
    rw [ev_part, ev_part]
    exact h (ρ :: rs) (congrArg Nat.succ hl) (fun σ hσ => by
      cases hσ with
      | head => exact hρ
      | tail _ k => exact hu σ k)

theorem cf_uc : ∀ rs : List (Nat → Q), UL rs → UC (cf rs)
  | [], _ => fun _ h => nomatch h
  | ρ :: rs, h => uc_cons ρ (h ρ (List.Mem.head _)) (cf rs) (cf_uc rs (fun σ hσ => h σ (List.Mem.tail _ hσ)))

theorem cf_len : ∀ rs : List (Nat → Q), (cf rs).length = rs.length
  | [] => rfl
  | _ :: rs => congrArg Nat.succ (cf_len rs)

theorem st_ul : ∀ rs : List (Nat → Q), UL rs → UL (rs.map st)
  | [], _ => fun _ h => nomatch h
  | ρ :: rs, h => fun σ hσ => by
    cases hσ with
    | head => exact st_un ρ (h ρ (List.Mem.head _))
    | tail _ k => exact st_ul rs (fun σ hσ => h σ (List.Mem.tail _ hσ)) σ k

theorem st_len : ∀ rs : List (Nat → Q), (rs.map st).length = rs.length
  | [] => rfl
  | _ :: rs => congrArg Nat.succ (st_len rs)

theorem lq_st : ∀ (rs : List (Nat → Q)) (b : Nat), b < rs.length → lq (cf (rs.map st)) b = qc ratR (lq (cf rs) b)
  | [], b, h => absurd h (Nat.not_lt_zero b)
  | ρ :: rs, 0, _ => by
    show lq (qv (st ρ) :: _) 0 = qc ratR (lq (qv ρ :: _) 0)
    rw [BgPlaq.lq0, BgPlaq.lq0]
    exact SheetSum.h4_ext _ _ (st0 ρ) (st1 ρ) (st2 ρ) (st3 ρ)
  | _ :: rs, b + 1, h => lq_st rs b (Nat.lt_of_succ_lt_succ h)

/-- **all links conjugated** -/
theorem int_star (n : Nat) (F F' : MP) (h : ∀ w w' : List (Nat → Q), w.length = n → w'.length = n → UC w → UC w' → (∀ b, b < n → lq w' b = qc ratR (lq w b)) →
    evC SU2.N F w' = evC SU2.N F' w) : integN SU2 haarSU2 n F = integN SU2 haarSU2 n F' :=
  int_st n F F' (fun rs hl hu => h (cf rs) (cf (rs.map st)) ((cf_len rs).trans hl) ((cf_len _).trans ((st_len rs).trans hl)) (cf_uc rs hu) (cf_uc _ (st_ul rs hu))
    (fun b hb => lq_st rs b (by rw [hl]; exact hb)))

theorem lq_lo : ∀ (u c : List (Nat → Q)) (d : Nat), d < u.length → lq (u ++ c) d = lq u d
  | [], _, d, h => absurd h (Nat.not_lt_zero d)
  | _ :: _, _, 0, _ => rfl
  | _ :: u, c, d + 1, h => lq_lo u c d (Nat.lt_of_succ_lt_succ h)

theorem lq_hi : ∀ (u c : List (Nat → Q)) (e : Nat), lq (u ++ c) (u.length + e) = lq c e
  | [], c, e => by
    show lq c (0 + e) = lq c e
    rw [Nat.zero_add]
  | σ :: u, c, e => by
    show lq (σ :: (u ++ c)) (u.length + 1 + e) = lq c e
    rw [show u.length + 1 + e = (u.length + e) + 1 by lib_nat]
    exact lq_hi u c e

end IntStar

#print axioms IntStar.dg_orth
#print axioms IntStar.mom_st
#print axioms IntStar.int_star
#print axioms IntStar.lq_hi
