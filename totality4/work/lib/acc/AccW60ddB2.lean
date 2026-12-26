/-
  lib/acc/AccW60ddB2.lean — T46 shared library, P vs NP cell 5' (round 1395, superlinear wires at every fixed depth for
  the second count bit). AccW60dd.w60dd with OR_n replaced by the second count bit b2: the band step is
  AccDepDBandB2.depd_band_b2 (constants 2000 and 4000 for 40 and 80), so the ladder uses Pd2 = 80 (d+1) 50 2^J with
  J = 54 (50 Lc)(1 + s) + 1, and fin_dd, hj_arith, tot_arith, bot_arith of AccW60dd are reused with Lc scaled by 50.
  w60dd_b2: a MOD_6 circuit with bottom layer, d further layers and a top computing b2 on n inputs with at most Lc n
  wires in every layer needs n < 8000 2^(2700 Lc (1 + V) + 1), V = Vf c F2 (d+1) 1 depending only on d and Lc:
  the wires per layer grow faster than any constant times n, at every fixed depth.
    Pd2, Fd2, k0f2, lo0f2, hi0f2, Lf2 (definitions); pd2_mono, fd2_ge, fd2_mono, fd2_p, sum_bound2, mul50a..d, hj_re,
    w60dd_b2
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW60dd
import lib.acc.AccDepDBandB2
namespace LibAccW60ddB2
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum gsum_congr cntS)
open LibAccDep3Red (bv)
open LibAccDepGen (Lay up)
open LibAccHashCnt (ind)
open LibAccHashAvg (cX)
open LibAccDep2Wire (Ns cntS_eq)
open LibAccDep3Fail (gsum_split)
open LibAccFailD (rnext)
open LibAccFailDT (TLay tl tc bigT bandT B0 Z0 Q1)
open LibAccScaleDT (GNT GBT GbigT NBig)
open LibAccLayerSums (WS ES BCs big_sum)
open LibAccPreSize (prop_small big_few)
open LibAccLadPick (lad iterG lad_ge lad_top)
open LibAccThrL (tcL bandE reachS kch thr tc_thr tl_thr kch_ok hi_eq)
open LibAccThrBound (fRL WL SL Vf GV sl_thr vf_mono es_thr ws_thr)
open LibAccThrBig (bc_thr)
open LibAccDepDBandB2 (depd_band_b2)
open LibAccSepLB2 (b2v)
open LibAccW60dd (nbig_split hj_arith bot_arith tot_arith fin_dd)


/-- the power factor. -/
def Pd2 (d Lc s : Nat) : Nat := 80 * (d + 1) * (50 * 2 ^ (54 * (50 * Lc) * (1 + s) + 1))

/-- the ladder step function. -/
def Fd2 (d Lc y v : Nat) : Nat := Pd2 d Lc ((d + 2) * y + v) * (y * Lc) + y

theorem pd2_mono (d Lc : Nat) : ∀ s s', s ≤ s' → Pd2 d Lc s ≤ Pd2 d Lc s' := fun s s' h =>
  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 50 (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (Nat.mul_le_mul_left _
    (Nat.add_le_add_left h 1)))))

theorem fd2_ge (d Lc : Nat) : ∀ y v, y ≤ Fd2 d Lc y v := fun _ _ => Nat.le_add_left _ _

theorem fd2_mono (d Lc : Nat) : ∀ y y' v v', y ≤ y' → v ≤ v' → Fd2 d Lc y v ≤ Fd2 d Lc y' v' := fun _ _ _ _ h1 h2 =>
  Nat.add_le_add (Nat.mul_le_mul (pd2_mono d Lc _ _ (Nat.add_le_add (Nat.mul_le_mul_left _ h1) h2))
    (Nat.mul_le_mul_right _ h1)) h1

theorem fd2_p (d Lc : Nat) : ∀ y v, Pd2 d Lc ((d + 1 + 1) * y + v) * (y * Lc) ≤ Fd2 d Lc y v :=
  fun _ _ => Nat.le_add_right _ _

/-- the chosen bottom band (ladder from 1 with c bands). -/
def k0f2 (N r c Lc : Nat) (Ls : List Lay) (ab : Nat → Nat → Nat) : Nat :=
  kch N (tcL r Ls) c 1 (GV c (Fd2 Ls.length Lc) Ls.length) (Ns ab)
def lo0f2 (N r c Lc : Nat) (Ls : List Lay) (ab : Nat → Nat → Nat) : Nat :=
  lad (GV c (Fd2 Ls.length Lc) Ls.length) 1 (c * 1) (k0f2 N r c Lc Ls ab + 1)
def hi0f2 (N r c Lc : Nat) (Ls : List Lay) (ab : Nat → Nat → Nat) : Nat :=
  lad (GV c (Fd2 Ls.length Lc) Ls.length) 1 (c * 1) (k0f2 N r c Lc Ls ab)
/-- the full threshold list above the bottom. -/
def Lf2 (N r c Lc : Nat) (Ls : List Lay) (ab : Nat → Nat → Nat) : List TLay :=
  thr N r c (GV c (Fd2 Ls.length Lc)) Ls (Q1 N (tcL r Ls) (lo0f2 N r c Lc Ls ab) (hi0f2 N r c Lc Ls ab) ab)
    (lo0f2 N r c Lc Ls ab)

theorem sum_bound2 (N r c Lc : Nat) (Ls : List Lay) (ab : Nat → Nat → Nat) :
    lo0f2 N r c Lc Ls ab + SL (Lf2 N r c Lc Ls ab) ≤ Vf c (Fd2 Ls.length Lc) (Ls.length + 1) 1 := by
  have t := lad_top (GV c (Fd2 Ls.length Lc) Ls.length) (fun z => fd2_ge _ _ z _) 1 (c * 1) (k0f2 N r c Lc Ls ab + 1)
  have s := sl_thr N r c (Fd2 Ls.length Lc) (fd2_ge _ _) (fd2_mono _ _) Ls
    (Q1 N (tcL r Ls) (lo0f2 N r c Lc Ls ab) (hi0f2 N r c Lc Ls ab) ab) (lo0f2 N r c Lc Ls ab)
  exact Nat.add_le_add t (Nat.le_trans s (vf_mono c _ (fd2_ge _ _) (fd2_mono _ _) _ _ _ t))


theorem mul50a {w L N : Nat} (h : w ≤ L * N) : 50 * w ≤ 50 * L * N := by
  have e : 50 * L * N = 50 * (L * N) := by lib_nat
  rw [e]; exact Nat.mul_le_mul_left 50 h

theorem mul50b {w S L N : Nat} (h : w ≤ S * (L * N)) : 50 * w ≤ S * (50 * L * N) := by
  have e : S * (50 * L * N) = 50 * (S * (L * N)) := by lib_nat
  rw [e]; exact Nat.mul_le_mul_left 50 h

theorem mul50c {c L e N : Nat} (h : c * L * 1 * e ≤ L * N) : c * (50 * L) * 1 * e ≤ 50 * L * N := by
  have e1 : c * (50 * L) * 1 * e = 50 * (c * L * 1 * e) := by lib_nat
  have e2 : 50 * L * N = 50 * (L * N) := by lib_nat
  rw [e1, e2]; exact Nat.mul_le_mul_left 50 h

theorem mul50d {c L e d N : Nat} (h : c * L * e ≤ d * (L * N)) : c * (50 * L) * e ≤ d * (50 * L * N) := by
  have e1 : c * (50 * L) * e = 50 * (c * L * e) := by lib_nat
  have e2 : d * (50 * L * N) = 50 * (d * (L * N)) := by lib_nat
  rw [e1, e2]; exact Nat.mul_le_mul_left 50 h

theorem hj_re (B p : Nat) : 8 * (250 * (B + 2)) * p = 8 * (5 * (B + 2)) * (50 * p) := by
  rw [show (250 : Nat) = 5 * 50 from rfl]
  generalize (50 : Nat) = c
  lib_nat

theorem w60dd_b2 (m r Lc : Nat) (ab hb : Nat → Nat → Nat) (Ls : List Lay) (T : Nat → Bool) (hL : 0 < Lc)
    (hW0 : gsum (fun t => cX (Ns ab t) (m + 1)) (tcL r Ls) ≤ Lc * (m + 1))
    (hW : WL r (Lc * (m + 1)) Ls)
    (hc : ∀ x, T (md 6 (gsum (up Ls (fun t => bv (m + 1) ab hb t x)) r)) = b2v x (m + 1))
    (hn : 160 * (50 * 2 ^ (54 * (50 * Lc) * (1 + Vf (4 * (Ls.length + 1) * Lc) (Fd2 Ls.length Lc) (Ls.length + 1) 1) + 1)) ≤ m + 1) :
    False := by
  have hc0 : 0 < 4 * (Ls.length + 1) * Lc := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) hL
  have hG : ∀ y, y ≤ GV (4 * (Ls.length + 1) * Lc) (Fd2 Ls.length Lc) Ls.length y := fun y => fd2_ge _ _ y _
  have htc : tc r (Lf2 (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab) = tcL r Ls := tc_thr _ _ _ _ _ _ _
  have htl : tl (Lf2 (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab) = Ls := tl_thr _ _ _ _ _ _ _
  have hlo : 1 ≤ lo0f2 (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab := lad_ge _ hG 1 _ _
  have hQ : ∀ t, t < fRL Ls → cX (Q1 (m + 1) (tcL r Ls) (lo0f2 (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab)
      (hi0f2 (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab) ab t) (m + 1) ≤ lo0f2 (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab :=
    fun t ht => by
      have ht' : t < tcL r Ls := by
        cases Ls with
        | nil => exact absurd ht (Nat.not_lt_zero t)
        | cons l Ls => exact ht
      exact prop_small (m + 1) (tcL r Ls) _ _ (Ns ab) t ht'
  -- band reach
  have k0 := kch_ok (m + 1) (tcL r Ls) (4 * (Ls.length + 1) * Lc) 1 (GV (4 * (Ls.length + 1) * Lc) (Fd2 Ls.length Lc) Ls.length)
    (Ns ab) hG hc0 Nat.one_pos
  have e0 : (4 * (Ls.length + 1) * Lc * 1) * gsum (fun t => cond (Z0 (m + 1) (tcL r Ls)
      (lo0f2 (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab) (hi0f2 (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab) ab t)
      (cX (Ns ab t) (m + 1)) 0) (tcL r Ls) ≤ Lc * (m + 1) := Nat.le_trans k0.2 hW0
  have es := es_thr (m + 1) r (4 * (Ls.length + 1) * Lc) (Lc * (m + 1)) (GV (4 * (Ls.length + 1) * Lc) (Fd2 Ls.length Lc))
    (fun j y => fd2_ge _ _ y _) hc0 Ls _ _ (Nat.lt_of_lt_of_le Nat.one_pos hlo) hW hQ
  have ws := ws_thr (m + 1) r (4 * (Ls.length + 1) * Lc) (Lc * (m + 1)) (GV (4 * (Ls.length + 1) * Lc) (Fd2 Ls.length Lc))
    Ls (Q1 (m + 1) (tcL r Ls) (lo0f2 (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab)
      (hi0f2 (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab) ab) (lo0f2 (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab) hW
  -- big gates
  have bc := bc_thr (m + 1) r (4 * (Ls.length + 1) * Lc) (Ls.length + 1) Lc (Fd2 Ls.length Lc) (Pd2 Ls.length Lc) hc0 hL
    (fd2_ge _ _) (fd2_mono _ _) (pd2_mono _ _) (fd2_p _ _) Ls 1 _ _ (lo0f2 (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab)
    (Nat.lt_of_lt_of_le Nat.one_pos hlo) (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.le_of_eq (Nat.add_comm 1 _)) hW hQ
  have bf := big_few (m + 1) (tcL r Ls) (hi0f2 (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab) (Ns ab)
  have hi0 := hi_eq (m + 1) (tcL r Ls) (4 * (Ls.length + 1) * Lc) 1 (GV (4 * (Ls.length + 1) * Lc) (Fd2 Ls.length Lc) Ls.length)
    (Ns ab) hG hc0 Nat.one_pos
  have sb := sum_bound2 (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab
  have sl := sl_thr (m + 1) r (4 * (Ls.length + 1) * Lc) (Fd2 Ls.length Lc) (fd2_ge _ _) (fd2_mono _ _) Ls
    (Q1 (m + 1) (tcL r Ls) (lo0f2 (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab)
      (hi0f2 (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab) ab) (lo0f2 (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab)
  have main := depd_band_b2 m r (lo0f2 (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab)
    (hi0f2 (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab)
    (54 * (50 * Lc) * (1 + (lo0f2 (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab + SL (Lf2 (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab))) + 1)
    ab hb (Lf2 (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab) T ?_ (fun x => by rw [htl]; exact hc x)
  · rw [htc, Nat.left_distrib 50] at main
    exact fin_dd (m + 1) (50 * Lc) _ (50 * _) (50 * _) _ _ Ls.length (Nat.mul_pos (by decide) hL) (Nat.succ_pos m) main
      (mul50a hW0) (mul50b ws) (mul50c e0) (mul50d es)
  · rw [nbig_split, htc]
    have hlo' : lo0f2 (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab ≤
        (Ls.length + 1 + 1) * lo0f2 (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab := by
      exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le _)))
    have h3 : Pd2 Ls.length Lc (lo0f2 (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab + SL (Lf2 (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab)) * Lc ≤ hi0f2 (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab + 1 := by
      show _ ≤ lad (GV (4 * (Ls.length + 1) * Lc) (Fd2 Ls.length Lc) Ls.length) 1 (4 * (Ls.length + 1) * Lc * 1)
        (kch (m + 1) (tcL r Ls) (4 * (Ls.length + 1) * Lc) 1 (GV (4 * (Ls.length + 1) * Lc) (Fd2 Ls.length Lc) Ls.length) (Ns ab)) + 1
      rw [hi0]
      refine Nat.le_succ_of_le (Nat.le_trans (Nat.mul_le_mul (pd2_mono _ _ _ _ ?_) ?_) (fd2_p _ _ _ _))
      · exact Nat.le_trans (Nat.add_le_add_left sl _) (Nat.add_le_add_right hlo' _)
      · exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul Lc).symm) (Nat.mul_le_mul_right Lc hlo)
    rw [hj_re]
    refine hj_arith _ _ _ (tot_arith _ _ _ Ls.length _ (bot_arith _ _ _ _ Lc (m + 1) hL bf hW0 h3) bc) ?_
    refine Nat.le_trans (Nat.mul_le_mul_left 160 (Nat.mul_le_mul_left 50 (Nat.pow_le_pow_right (by decide) ?_))) hn
    exact Nat.succ_le_succ (Nat.mul_le_mul_left _ (Nat.add_le_add_left sb 1))


end LibAccW60ddB2

#print axioms LibAccW60ddB2.pd2_mono
#print axioms LibAccW60ddB2.fd2_ge
#print axioms LibAccW60ddB2.fd2_mono
#print axioms LibAccW60ddB2.fd2_p
#print axioms LibAccW60ddB2.sum_bound2
#print axioms LibAccW60ddB2.mul50a
#print axioms LibAccW60ddB2.mul50b
#print axioms LibAccW60ddB2.mul50c
#print axioms LibAccW60ddB2.mul50d
#print axioms LibAccW60ddB2.hj_re
#print axioms LibAccW60ddB2.w60dd_b2
