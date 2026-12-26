/-
  lib/acc/AccW60dd.lean — T46 shared library, P vs NP cell 5' (round 1067, wall W60 at any depth for OR).
  Chattopadhyay–Goyal–Pudlak–Therien (FOCS 2006) superlinear wires at every fixed depth, for OR_n, in this library's
  form (hash families, linear Davenport bound, thresholds chosen layer by layer with ladders). Big gates are split
  into bottom and per-layer counts (nbig_split); the ladder step Fd y v = Pd((d+2) y + v) y Lc + y with
  Pd(s) = 80 (d+1) 2^(54 Lc (1+s) + 1) (pd_mono, fd_ge, fd_mono, fd_p); the bottom band is chosen from the ladder at 1
  (k0f, lo0f, hi0f, Lf, sum_bound). With the layer bounds of AccThrBound and AccThrBig, AccDepDBand.depd_band gives a
  contradiction (hj_arith, bot_arith, tot_arith, fin_dd): a MOD_6 circuit with bottom layer, d further layers and a
  top computing OR on n inputs with at most Lc n wires in every layer needs n < 160 2^(54 Lc (1 + V) + 1), where
  V = Vf c F (d+1) 1 depends only on d and Lc (w60dd).
    k0f, lo0f, hi0f, Lf, Pd, Fd (definitions); nbig_split, pd_mono, fd_ge, fd_mono, fd_p, sum_bound, hj_arith,
    bot_arith, tot_arith, fin_dd, cancel_r, w60dd
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccThrBig
namespace LibAccW60dd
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
open LibAccDepDBand (depd_band)

/-- big gates: bottom count plus per-layer counts. -/
theorem nbig_split (n r lo0 hi0 : Nat) (ab : Nat → Nat → Nat) (L : List TLay) :
    NBig n r lo0 hi0 ab L = cntS (B0 n hi0 ab) (tc r L) + BCs n r L (Q1 n (tc r L) lo0 hi0 ab) := by
  show gsum (fun k => ind (GbigT n r lo0 hi0 ab L k)) (tc r L + GNT r L) = _
  rw [gsum_split, cntS_eq, ← big_sum]
  have a := gsum_congr (fun k => ind (GbigT n r lo0 hi0 ab L k)) (fun t => ind (B0 n hi0 ab t)) (tc r L)
    (fun k hk => by
      show ind (cond (Nat.blt k (tc r L)) _ _) = _
      rw [LibAccSignQ.blt_lt hk]; rfl)
  have b := gsum_congr (fun i => ind (GbigT n r lo0 hi0 ab L (tc r L + i)))
    (fun k => ind (GBT n r L (Q1 n (tc r L) lo0 hi0 ab) k)) (GNT r L) (fun i _ => by
      show ind (cond (Nat.blt (tc r L + i) (tc r L)) _ (GBT n r L _ (tc r L + i - tc r L))) = _
      rw [LibAccSignQ.blt_ge, LibAccSep3.add_sub_l]; rfl)
  rw [a, b]

/-- the power factor. -/
def Pd (d Lc s : Nat) : Nat := 80 * (d + 1) * 2 ^ (54 * Lc * (1 + s) + 1)

/-- the ladder step function. -/
def Fd (d Lc y v : Nat) : Nat := Pd d Lc ((d + 2) * y + v) * (y * Lc) + y

theorem pd_mono (d Lc : Nat) : ∀ s s', s ≤ s' → Pd d Lc s ≤ Pd d Lc s' := fun s s' h =>
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (Nat.mul_le_mul_left _
    (Nat.add_le_add_left h 1))))

theorem fd_ge (d Lc : Nat) : ∀ y v, y ≤ Fd d Lc y v := fun _ _ => Nat.le_add_left _ _

theorem fd_mono (d Lc : Nat) : ∀ y y' v v', y ≤ y' → v ≤ v' → Fd d Lc y v ≤ Fd d Lc y' v' := fun _ _ _ _ h1 h2 =>
  Nat.add_le_add (Nat.mul_le_mul (pd_mono d Lc _ _ (Nat.add_le_add (Nat.mul_le_mul_left _ h1) h2))
    (Nat.mul_le_mul_right _ h1)) h1

theorem fd_p (d Lc : Nat) : ∀ y v, Pd d Lc ((d + 1 + 1) * y + v) * (y * Lc) ≤ Fd d Lc y v :=
  fun _ _ => Nat.le_add_right _ _

/-- the chosen bottom band (ladder from 1 with c bands). -/
def k0f (N r c Lc : Nat) (Ls : List Lay) (ab : Nat → Nat → Nat) : Nat :=
  kch N (tcL r Ls) c 1 (GV c (Fd Ls.length Lc) Ls.length) (Ns ab)
def lo0f (N r c Lc : Nat) (Ls : List Lay) (ab : Nat → Nat → Nat) : Nat :=
  lad (GV c (Fd Ls.length Lc) Ls.length) 1 (c * 1) (k0f N r c Lc Ls ab + 1)
def hi0f (N r c Lc : Nat) (Ls : List Lay) (ab : Nat → Nat → Nat) : Nat :=
  lad (GV c (Fd Ls.length Lc) Ls.length) 1 (c * 1) (k0f N r c Lc Ls ab)
/-- the full threshold list above the bottom. -/
def Lf (N r c Lc : Nat) (Ls : List Lay) (ab : Nat → Nat → Nat) : List TLay :=
  thr N r c (GV c (Fd Ls.length Lc)) Ls (Q1 N (tcL r Ls) (lo0f N r c Lc Ls ab) (hi0f N r c Lc Ls ab) ab)
    (lo0f N r c Lc Ls ab)

theorem sum_bound (N r c Lc : Nat) (Ls : List Lay) (ab : Nat → Nat → Nat) :
    lo0f N r c Lc Ls ab + SL (Lf N r c Lc Ls ab) ≤ Vf c (Fd Ls.length Lc) (Ls.length + 1) 1 := by
  have t := lad_top (GV c (Fd Ls.length Lc) Ls.length) (fun z => fd_ge _ _ z _) 1 (c * 1) (k0f N r c Lc Ls ab + 1)
  have s := sl_thr N r c (Fd Ls.length Lc) (fd_ge _ _) (fd_mono _ _) Ls
    (Q1 N (tcL r Ls) (lo0f N r c Lc Ls ab) (hi0f N r c Lc Ls ab) ab) (lo0f N r c Lc Ls ab)
  exact Nat.add_le_add t (Nat.le_trans s (vf_mono c _ (fd_ge _ _) (fd_mono _ _) _ _ _ t))

theorem hj_arith (B p N : Nat) (h1 : B * (80 * p) ≤ N) (h2 : 160 * p ≤ N) : 8 * (5 * (B + 2)) * p ≤ N := by
  have e : 2 * (8 * (5 * (B + 2)) * p) = B * (80 * p) + 160 * p := by lib_nat
  have f : 2 * (8 * (5 * (B + 2)) * p) ≤ 2 * N := by
    rw [e]
    have e2 : 2 * N = N + N := by lib_nat
    rw [e2]; exact Nat.add_le_add h1 h2
  exact Nat.le_of_mul_le_mul_left f (by decide)

theorem bot_arith (Bb P h W Lc N : Nat) (hL : 0 < Lc) (h1 : Bb * (h + 1) ≤ W) (h2 : W ≤ Lc * N)
    (h3 : P * Lc ≤ h + 1) : Bb * P ≤ N := by
  have a : Bb * P * Lc ≤ N * Lc := by
    have e : Bb * P * Lc = Bb * (P * Lc) := by lib_nat
    have e2 : N * Lc = Lc * N := Nat.mul_comm N Lc
    rw [e, e2]
    exact Nat.le_trans (Nat.mul_le_mul_left Bb h3) (Nat.le_trans h1 h2)
  exact Nat.le_of_mul_le_mul_right a hL

theorem tot_arith (Bb BC p d N : Nat) (h1 : Bb * (80 * (d + 1) * p) ≤ N) (h2 : BC * (80 * (d + 1) * p) ≤ d * N) :
    (Bb + BC) * (80 * p) ≤ N := by
  have a : (Bb + BC) * (80 * p) * (d + 1) ≤ N * (d + 1) := by
    have e : (Bb + BC) * (80 * p) * (d + 1) = Bb * (80 * (d + 1) * p) + BC * (80 * (d + 1) * p) := by lib_nat
    have e2 : N * (d + 1) = N + d * N := by lib_nat
    rw [e, e2]; exact Nat.add_le_add h1 h2
  exact Nat.le_of_mul_le_mul_right a (Nat.succ_pos d)

theorem fin_dd (N Lc S w0 ws e0 es d : Nat) (hL : 0 < Lc) (hN : 0 < N)
    (main : 2 * N * (54 * Lc * (1 + S) + 1) ≤ 80 * (w0 + ws) + N + 2 * (e0 + es) * (54 * Lc * (1 + S) + 1))
    (h0 : w0 ≤ Lc * N) (hs : ws ≤ S * (Lc * N)) (he0 : 4 * (d + 1) * Lc * 1 * e0 ≤ Lc * N)
    (hes : 4 * (d + 1) * Lc * es ≤ d * (Lc * N)) : False := by
  have e4 : 4 * (e0 + es) ≤ N := by
    have a : 4 * (e0 + es) * ((d + 1) * Lc) ≤ N * ((d + 1) * Lc) := by
      have e : 4 * (e0 + es) * ((d + 1) * Lc) = 4 * (d + 1) * Lc * 1 * e0 + 4 * (d + 1) * Lc * es := by lib_nat
      have e2 : N * ((d + 1) * Lc) = Lc * N + d * (Lc * N) := by lib_nat
      rw [e, e2]; exact Nat.add_le_add he0 hes
    exact Nat.le_of_mul_le_mul_right a (Nat.mul_pos (Nat.succ_pos d) hL)
  generalize hJ : 54 * Lc * (1 + S) + 1 = J at main
  have w : w0 + ws ≤ (1 + S) * (Lc * N) := by
    have e : (1 + S) * (Lc * N) = Lc * N + S * (Lc * N) := by lib_nat
    rw [e]; exact Nat.add_le_add h0 hs
  have m2 : 2 * (2 * N * J) ≤ 160 * ((1 + S) * (Lc * N)) + 2 * N + N * J := by
    refine Nat.le_trans (Nat.mul_le_mul_left 2 main) ?_
    have e : 2 * (80 * (w0 + ws) + N + 2 * (e0 + es) * J) = 160 * (w0 + ws) + 2 * N + (4 * (e0 + es)) * J := by lib_nat
    rw [e]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 160 w) _) (Nat.mul_le_mul_right J e4)
  rw [← hJ] at m2
  have e : 2 * (2 * N * (54 * Lc * (1 + S) + 1)) = (162 * ((1 + S) * (Lc * N)) + 3 * N) + (54 * Lc * (1 + S) * N + N) := by
    lib_nat
  have e2 : 160 * ((1 + S) * (Lc * N)) + 2 * N + N * (54 * Lc * (1 + S) + 1) =
      (160 * ((1 + S) * (Lc * N)) + 2 * N) + (54 * Lc * (1 + S) * N + N) := by lib_nat
  rw [e, e2] at m2
  generalize (1 + S) * (Lc * N) = X at m2
  generalize 54 * Lc * (1 + S) * N + N = Y at m2
  have l : 160 * X + 2 * N < 162 * X + 3 * N :=
    Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right X (by decide)) (Nat.mul_lt_mul_of_pos_right (by decide) hN)
  have l2 := Nat.add_lt_add_left l Y
  rw [Nat.add_comm Y, Nat.add_comm Y] at l2
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le l2 m2)

theorem cancel_r (a b c : Nat) (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := Nat.le_of_mul_le_mul_right h hc

/-- **W60dd: wires of MOD_6 circuits of any depth for OR_n.** A MOD_6 circuit with bottom layer (ab, hb), d = |Ls|
    further layers Ls and a top over r values, computing OR on n = m + 1 inputs, whose every layer has at most
    Lc n wires, needs n < 160 2^(54 Lc (1 + V) + 1) where V = Vf c F (d + 1) 1 depends only on d and Lc
    (c = 4 (d+1) Lc, F = Fd d Lc): a tower-type function, so the wires per layer grow like n lambda_d(n). -/
theorem w60dd (m r Lc : Nat) (ab hb : Nat → Nat → Nat) (Ls : List Lay) (T : Nat → Bool) (hL : 0 < Lc)
    (hW0 : gsum (fun t => cX (Ns ab t) (m + 1)) (tcL r Ls) ≤ Lc * (m + 1))
    (hW : WL r (Lc * (m + 1)) Ls)
    (hc : ∀ x, T (md 6 (gsum (up Ls (fun t => bv (m + 1) ab hb t x)) r)) = LibAccDavCover.anyT x (m + 1))
    (hn : 160 * 2 ^ (54 * Lc * (1 + Vf (4 * (Ls.length + 1) * Lc) (Fd Ls.length Lc) (Ls.length + 1) 1) + 1) ≤ m + 1) :
    False := by
  have hc0 : 0 < 4 * (Ls.length + 1) * Lc := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) hL
  have hG : ∀ y, y ≤ GV (4 * (Ls.length + 1) * Lc) (Fd Ls.length Lc) Ls.length y := fun y => fd_ge _ _ y _
  have htc : tc r (Lf (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab) = tcL r Ls := tc_thr _ _ _ _ _ _ _
  have htl : tl (Lf (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab) = Ls := tl_thr _ _ _ _ _ _ _
  have hlo : 1 ≤ lo0f (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab := lad_ge _ hG 1 _ _
  have hQ : ∀ t, t < fRL Ls → cX (Q1 (m + 1) (tcL r Ls) (lo0f (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab)
      (hi0f (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab) ab t) (m + 1) ≤ lo0f (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab :=
    fun t ht => by
      have ht' : t < tcL r Ls := by
        cases Ls with
        | nil => exact absurd ht (Nat.not_lt_zero t)
        | cons l Ls => exact ht
      exact prop_small (m + 1) (tcL r Ls) _ _ (Ns ab) t ht'
  -- band reach
  have k0 := kch_ok (m + 1) (tcL r Ls) (4 * (Ls.length + 1) * Lc) 1 (GV (4 * (Ls.length + 1) * Lc) (Fd Ls.length Lc) Ls.length)
    (Ns ab) hG hc0 Nat.one_pos
  have e0 : (4 * (Ls.length + 1) * Lc * 1) * gsum (fun t => cond (Z0 (m + 1) (tcL r Ls)
      (lo0f (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab) (hi0f (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab) ab t)
      (cX (Ns ab t) (m + 1)) 0) (tcL r Ls) ≤ Lc * (m + 1) := Nat.le_trans k0.2 hW0
  have es := es_thr (m + 1) r (4 * (Ls.length + 1) * Lc) (Lc * (m + 1)) (GV (4 * (Ls.length + 1) * Lc) (Fd Ls.length Lc))
    (fun j y => fd_ge _ _ y _) hc0 Ls _ _ (Nat.lt_of_lt_of_le Nat.one_pos hlo) hW hQ
  have ws := ws_thr (m + 1) r (4 * (Ls.length + 1) * Lc) (Lc * (m + 1)) (GV (4 * (Ls.length + 1) * Lc) (Fd Ls.length Lc))
    Ls (Q1 (m + 1) (tcL r Ls) (lo0f (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab)
      (hi0f (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab) ab) (lo0f (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab) hW
  -- big gates
  have bc := bc_thr (m + 1) r (4 * (Ls.length + 1) * Lc) (Ls.length + 1) Lc (Fd Ls.length Lc) (Pd Ls.length Lc) hc0 hL
    (fd_ge _ _) (fd_mono _ _) (pd_mono _ _) (fd_p _ _) Ls 1 _ _ (lo0f (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab)
    (Nat.lt_of_lt_of_le Nat.one_pos hlo) (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.le_of_eq (Nat.add_comm 1 _)) hW hQ
  have bf := big_few (m + 1) (tcL r Ls) (hi0f (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab) (Ns ab)
  have hi0 := hi_eq (m + 1) (tcL r Ls) (4 * (Ls.length + 1) * Lc) 1 (GV (4 * (Ls.length + 1) * Lc) (Fd Ls.length Lc) Ls.length)
    (Ns ab) hG hc0 Nat.one_pos
  have sb := sum_bound (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab
  have sl := sl_thr (m + 1) r (4 * (Ls.length + 1) * Lc) (Fd Ls.length Lc) (fd_ge _ _) (fd_mono _ _) Ls
    (Q1 (m + 1) (tcL r Ls) (lo0f (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab)
      (hi0f (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab) ab) (lo0f (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab)
  have main := depd_band m r (lo0f (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab)
    (hi0f (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab)
    (54 * Lc * (1 + (lo0f (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab + SL (Lf (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab))) + 1)
    ab hb (Lf (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab) T ?_ (fun x => by rw [htl]; exact hc x)
  · rw [htc] at main
    exact fin_dd (m + 1) Lc _ _ _ _ _ Ls.length hL (Nat.succ_pos m) main hW0 ws e0 es
  · rw [nbig_split, htc]
    have hlo' : lo0f (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab ≤
        (Ls.length + 1 + 1) * lo0f (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab := by
      exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le _)))
    have h3 : Pd Ls.length Lc (lo0f (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab + SL (Lf (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab)) * Lc ≤ hi0f (m + 1) r (4 * (Ls.length + 1) * Lc) Lc Ls ab + 1 := by
      show _ ≤ lad (GV (4 * (Ls.length + 1) * Lc) (Fd Ls.length Lc) Ls.length) 1 (4 * (Ls.length + 1) * Lc * 1)
        (kch (m + 1) (tcL r Ls) (4 * (Ls.length + 1) * Lc) 1 (GV (4 * (Ls.length + 1) * Lc) (Fd Ls.length Lc) Ls.length) (Ns ab)) + 1
      rw [hi0]
      refine Nat.le_succ_of_le (Nat.le_trans (Nat.mul_le_mul (pd_mono _ _ _ _ ?_) ?_) (fd_p _ _ _ _))
      · exact Nat.le_trans (Nat.add_le_add_left sl _) (Nat.add_le_add_right hlo' _)
      · exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul Lc).symm) (Nat.mul_le_mul_right Lc hlo)
    refine hj_arith _ _ _ (tot_arith _ _ _ Ls.length _ (bot_arith _ _ _ _ Lc (m + 1) hL bf hW0 h3) bc) ?_
    refine Nat.le_trans (Nat.mul_le_mul_left 160 (Nat.pow_le_pow_right (by decide) ?_)) hn
    exact Nat.succ_le_succ (Nat.mul_le_mul_left _ (Nat.add_le_add_left sb 1))

end LibAccW60dd

#print axioms LibAccW60dd.nbig_split
#print axioms LibAccW60dd.pd_mono
#print axioms LibAccW60dd.fd_ge
#print axioms LibAccW60dd.fd_mono
#print axioms LibAccW60dd.fd_p
#print axioms LibAccW60dd.sum_bound
#print axioms LibAccW60dd.hj_arith
#print axioms LibAccW60dd.bot_arith
#print axioms LibAccW60dd.tot_arith
#print axioms LibAccW60dd.fin_dd
#print axioms LibAccW60dd.cancel_r
#print axioms LibAccW60dd.w60dd
