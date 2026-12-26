/-
  lib/acc/AccThrBig.lean — T46 shared library, P vs NP cell 5' (round 1066, big gates under the chosen thresholds).
  For the layer-by-layer thresholds AccThrL.thr with ladder steps GV j z = F z (Vf j z): if F y v >= P((d+1) y + v) y Lc
  for a monotone P, and every layer has at most Lc n wires, then the per-layer big counts satisfy
  BCs P(sigma + SL) <= (number of layers) n, where sigma <= a x is the sum of the lower thresholds below and
  a + (number of layers) <= d (bc_thr). Each layer: big (hi + 1) <= reach <= x Lc n, and hi = F(lo, Vf lo) bounds
  P(total) x Lc because the total of the lower thresholds is at most (d+1) lo + Vf lo.
    rdist, massoc, bc_thr
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccThrBound
namespace LibAccThrBig
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum cntS)
open LibAccDepGen (Lay)
open LibAccHashAvg (cX)
open LibAccDep2Wire (Ns)
open LibAccFailD (rnext)
open LibAccFailDT (TLay tc bigT bandT)
open LibAccLayerSums (BCs)
open LibAccPreSize (layer_reach prop_small big_few)
open LibAccLadPick (lad iterG lad_ge lad_top)
open LibAccThrL (tcL kch thr tc_thr kch_ok hi_eq)
open LibAccThrBound (fRL WL SL Vf GV sl_thr vf_mono lo_ge)

theorem rdist (a b c : Nat) : (a + b) * c = a * c + b * c := by lib_nat
theorem massoc (a b c : Nat) : a * b * c = a * (b * c) := by lib_nat

/-- **Big gates of the chosen thresholds are few.** If F y v >= P ((d+1) y + v) y Lc for a monotone P, then for the
    thresholds thr with steps GV, BCs P (sigma + SL) <= (number of layers) n, where sigma <= a x is the sum of the
    lower thresholds below and a + (number of layers) <= d. -/
theorem bc_thr (n r c d Lc : Nat) (F : Nat → Nat → Nat) (P : Nat → Nat) (hc : 0 < c) (hL : 0 < Lc)
    (hF : ∀ y v, y ≤ F y v) (hm : ∀ y y' v v', y ≤ y' → v ≤ v' → F y v ≤ F y' v')
    (hP : ∀ s s', s ≤ s' → P s ≤ P s') (hFP : ∀ y v, P ((d + 1) * y + v) * (y * Lc) ≤ F y v) :
    ∀ (Ls : List Lay) (a : Nat) (Q : Nat → Nat → Bool) (x σ : Nat), 0 < x → σ ≤ a * x → a + Ls.length ≤ d →
    WL r (Lc * n) Ls → (∀ t, t < fRL Ls → cX (Q t) n ≤ x) →
    BCs n r (thr n r c (GV c F) Ls Q x) Q * P (σ + SL (thr n r c (GV c F) Ls Q x)) ≤ Ls.length * n
  | [], _, _, _, _, _, _, _, _, _ => by show 0 * _ ≤ 0 * n; rw [Nat.zero_mul]; exact Nat.zero_le _
  | (R, w, h) :: Ls, a, Q, x, σ, hx, hσ, had, ⟨hw, hws⟩, hQ => by
    show (cntS (bigT n _ (rnext R w Q)) (tc r (thr n r c (GV c F) Ls _ _)) + BCs n r (thr n r c (GV c F) Ls _ _) _) *
      P (σ + (_ + SL (thr n r c (GV c F) Ls _ _))) ≤ (Ls.length + 1) * n
    rw [tc_thr, rdist, Nat.succ_mul, Nat.add_comm (Ls.length * n) n]
    have hG : ∀ y, y ≤ GV c F Ls.length y := fun y => hF y _
    have hi := hi_eq n (tcL r Ls) c x (GV c F Ls.length) (rnext R w Q) hG hc hx
    have lox := lo_ge n (tcL r Ls) c x (GV c F Ls.length) (rnext R w Q) hG
    generalize hk : kch n (tcL r Ls) c x (GV c F Ls.length) (rnext R w Q) = k at hi lox
    generalize hlo : lad (GV c F Ls.length) x (c * x) (k + 1) = lo at hi lox
    generalize hhi : lad (GV c F Ls.length) x (c * x) k = hv at hi
    have bf := big_few n (tcL r Ls) hv (rnext R w Q)
    have lr := layer_reach n R (tcL r Ls) x w Q hQ
    have sl := sl_thr n r c F hF hm Ls
      (fun i j => !(bigT n hv (rnext R w Q) i || bandT n (tcL r Ls) lo hv (rnext R w Q) i) && rnext R w Q i j) lo
    have hx' : 0 < lo := Nat.lt_of_lt_of_le hx lox
    have had' : a + 1 + Ls.length ≤ d := by
      have e : a + 1 + Ls.length = a + (Ls.length + 1) := by lib_nat
      rw [e]; exact had
    have ih := bc_thr n r c d Lc F P hc hL hF hm hP hFP Ls (a + 1)
      (fun i j => !(bigT n hv (rnext R w Q) i || bandT n (tcL r Ls) lo hv (rnext R w Q) i) && rnext R w Q i j) lo (σ + lo)
      hx' (by
        have e : (a + 1) * lo = a * lo + lo := Nat.succ_mul a lo
        rw [e]; exact Nat.add_le_add_right (Nat.le_trans hσ (Nat.mul_le_mul_left a lox)) lo) had' hws (fun t ht => by
        have ht' : t < tcL r Ls := by
          cases Ls with
          | nil => exact absurd ht (Nat.not_lt_zero t)
          | cons l Ls => exact ht
        exact prop_small n (tcL r Ls) _ _ (rnext R w Q) t ht')
    generalize SL (thr n r c (GV c F) Ls
      (fun i j => !(bigT n hv (rnext R w Q) i || bandT n (tcL r Ls) lo hv (rnext R w Q) i) && rnext R w Q i j) lo) = s at sl ih ⊢
    -- head layer
    have head : cntS (bigT n hv (rnext R w Q)) (tcL r Ls) * P (σ + (lo + s)) ≤ n := by
      have s1 : σ + (lo + s) ≤ (d + 1) * lo + Vf c F Ls.length lo := by
        have q1 : σ ≤ d * lo := Nat.le_trans hσ (Nat.le_trans (Nat.mul_le_mul_left a lox)
          (Nat.mul_le_mul_right lo (Nat.le_trans (Nat.le_add_right a (1 + Ls.length)) (by
            have e : a + (1 + Ls.length) = a + 1 + Ls.length := by lib_nat
            rw [e]; exact had'))))
        have e : (d + 1) * lo + Vf c F Ls.length lo = d * lo + (lo + Vf c F Ls.length lo) := by lib_nat
        rw [e]
        exact Nat.add_le_add q1 (Nat.add_le_add_left sl lo)
      have p1 := hP _ _ s1
      have f1 := hFP lo (Vf c F Ls.length lo)
      have hvge : P (σ + (lo + s)) * (lo * Lc) ≤ hv + 1 := by
        rw [hi]; exact Nat.le_succ_of_le (Nat.le_trans (Nat.mul_le_mul_right _ p1) f1)
      have t1 : (cntS (bigT n hv (rnext R w Q)) (tcL r Ls) * P (σ + (lo + s))) * (lo * Lc) ≤ (lo * Lc) * n := by
        generalize cntS (bigT n hv (rnext R w Q)) (tcL r Ls) = b at bf ⊢
        generalize P (σ + (lo + s)) = p at hvge ⊢
        refine Nat.le_trans (Nat.le_of_eq (massoc b p (lo * Lc))) ?_
        refine Nat.le_trans (Nat.mul_le_mul_left b hvge) ?_
        refine Nat.le_trans bf (Nat.le_trans lr ?_)
        refine Nat.le_trans (Nat.mul_le_mul_left x hw) ?_
        have e : lo * Lc * n = lo * (Lc * n) := by lib_nat
        rw [e]; exact Nat.mul_le_mul_right _ lox
      rw [Nat.mul_comm (lo * Lc) n] at t1
      exact Nat.le_of_mul_le_mul_right t1 (Nat.mul_pos hx' hL)
    refine Nat.add_le_add head ?_
    have ih' := ih
    rw [Nat.add_assoc] at ih'
    exact ih'

end LibAccThrBig

#print axioms LibAccThrBig.rdist
#print axioms LibAccThrBig.massoc
#print axioms LibAccThrBig.bc_thr
