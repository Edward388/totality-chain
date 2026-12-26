/-
  lib/acc/AccThrBound.lean — T46 shared library, P vs NP cell 5' (round 1065, bounds for the chosen thresholds).
  For the thresholds of AccThrL.thr on a circuit whose layers each have at most Lw wires (WL): the band reach is
  light, c ES <= (number of layers) Lw (es_thr), the weighted wires are WS <= (x + SL) Lw (ws_thr; SL = sum of the
  chosen lower thresholds), and with ladder steps GV j z = F z (Vf j z) the lower thresholds add up to at most
  Vf (number of layers) x (iter_start, vf_mono, sl_thr), where Vf is defined by recursion on the number of layers.
    fRL, WL, SL, Vf, GV (definitions); lo_ge, es_thr, ws_thr, iter_start, vf_mono, sl_thr
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccThrL
namespace LibAccThrBound
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum)
open LibAccDepGen (Lay)
open LibAccHashAvg (cX)
open LibAccDep2Wire (Ns)
open LibAccFailD (rnext)
open LibAccFailDT (TLay tl tc bigT bandT)
open LibAccLayerSums (WS ES)
open LibAccPreSize (layer_reach prop_small)
open LibAccLadPick (lad iterG lad_ge lad_top lad_dec)
open LibAccThrL (tcL bandE reachS kch thr tc_thr kch_ok)

/-- first gate count of a plain layer list (0 if none). -/
def fRL : List Lay → Nat
  | [] => 0
  | (R, _, _) :: _ => R

/-- every layer has at most Lw wires. -/
def WL (r Lw : Nat) : List Lay → Prop
  | [] => True
  | (R, w, _) :: Ls => gsum (fun i => cX (Ns w i) R) (tcL r Ls) ≤ Lw ∧ WL r Lw Ls

/-- sum of the lower thresholds of a threshold list. -/
def SL : List TLay → Nat
  | [] => 0
  | (_, lo, _) :: L => lo + SL L

theorem lo_ge (n m c x : Nat) (G : Nat → Nat) (pre : Nat → Nat → Bool) (hG : ∀ y, y ≤ G y) :
    x ≤ lad G x (c * x) (kch n m c x G pre + 1) := lad_ge G hG x _ _

/-- **Band reach of the chosen thresholds:** c ES <= (number of layers) Lw. -/
theorem es_thr (n r c Lw : Nat) (Gf : Nat → Nat → Nat) (hG : ∀ j y, y ≤ Gf j y) (hc : 0 < c) :
    ∀ (Ls : List Lay) (Q : Nat → Nat → Bool) (x : Nat), 0 < x → WL r Lw Ls →
    (∀ t, t < fRL Ls → cX (Q t) n ≤ x) → c * ES n r (thr n r c Gf Ls Q x) Q ≤ Ls.length * Lw
  | [], _, _, _, _, _ => by show c * 0 ≤ 0 * Lw; rw [Nat.mul_zero]; exact Nat.zero_le _
  | (R, w, h) :: Ls, Q, x, hx, ⟨hw, hws⟩, hQ => by
    show c * (gsum (fun i => cond (bandT n (tc r (thr n r c Gf Ls _ _)) _ _ (rnext R w Q) i) (cX (rnext R w Q i) n) 0)
      (tc r (thr n r c Gf Ls _ _)) + ES n r (thr n r c Gf Ls _ _) _) ≤ (Ls.length + 1) * Lw
    rw [tc_thr, Nat.left_distrib, Nat.succ_mul, Nat.add_comm (Ls.length * Lw) Lw]
    have ok := (kch_ok n (tcL r Ls) c x (Gf Ls.length) (rnext R w Q) (hG _) hc hx).2
    have lr := layer_reach n R (tcL r Ls) x w Q hQ
    have a : x * (c * bandE n (tcL r Ls) (rnext R w Q) (lad (Gf Ls.length) x (c * x))
        (kch n (tcL r Ls) c x (Gf Ls.length) (rnext R w Q))) ≤ x * Lw := by
      refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans ok (Nat.le_trans lr (Nat.mul_le_mul_left x hw)))
      show x * (c * _) = c * x * _
      generalize bandE _ _ _ _ _ = e
      lib_nat
    refine Nat.add_le_add (Nat.le_of_mul_le_mul_left a hx) ?_
    have hx' := Nat.lt_of_lt_of_le hx (lo_ge n (tcL r Ls) c x (Gf Ls.length) (rnext R w Q) (hG _))
    refine es_thr n r c Lw Gf hG hc Ls _ _ hx' hws (fun t ht => ?_)
    have ht' : t < tcL r Ls := by
      cases Ls with
      | nil => exact absurd ht (Nat.not_lt_zero t)
      | cons l Ls => exact ht
    exact prop_small n (tcL r Ls) _ _ (rnext R w Q) t ht'

/-- **Weighted wires of the chosen thresholds:** WS <= (x + SL) Lw. -/
theorem ws_thr (n r c Lw : Nat) (Gf : Nat → Nat → Nat) :
    ∀ (Ls : List Lay) (Q : Nat → Nat → Bool) (x : Nat), WL r Lw Ls →
    WS r x (thr n r c Gf Ls Q x) ≤ (x + SL (thr n r c Gf Ls Q x)) * Lw
  | [], _, _, _ => Nat.zero_le _
  | (R, w, h) :: Ls, Q, x, ⟨hw, hws⟩ => by
    show x * gsum (fun i => cX (Ns w i) R) (tc r (thr n r c Gf Ls _ _)) + WS r _ (thr n r c Gf Ls _ _) ≤
      (x + (_ + SL (thr n r c Gf Ls _ _))) * Lw
    rw [tc_thr]
    have ih := ws_thr n r c Lw Gf Ls
      (fun i j => !(bigT n (lad (Gf Ls.length) x (c * x) (kch n (tcL r Ls) c x (Gf Ls.length) (rnext R w Q)))
        (rnext R w Q) i ||
      bandT n (tcL r Ls) (lad (Gf Ls.length) x (c * x) (kch n (tcL r Ls) c x (Gf Ls.length) (rnext R w Q) + 1))
        (lad (Gf Ls.length) x (c * x) (kch n (tcL r Ls) c x (Gf Ls.length) (rnext R w Q))) (rnext R w Q) i) &&
      rnext R w Q i j)
      (lad (Gf Ls.length) x (c * x) (kch n (tcL r Ls) c x (Gf Ls.length) (rnext R w Q) + 1)) hws
    refine Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left x hw) ih) (Nat.le_of_eq ?_)
    generalize lad (Gf Ls.length) x (c * x) (kch n (tcL r Ls) c x (Gf Ls.length) (rnext R w Q) + 1) = lo
    generalize SL _ = s
    lib_nat

/-- upper bound for the sum of the lower thresholds of j layers above a layer with lower threshold y. -/
def Vf (c : Nat) (F : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | j + 1, y => iterG (fun z => F z (Vf c F j z)) y (c * y) + Vf c F j (iterG (fun z => F z (Vf c F j z)) y (c * y))

/-- the ladder steps: a layer with j layers above uses z -> F z (Vf j z). -/
def GV (c : Nat) (F : Nat → Nat → Nat) (j z : Nat) : Nat := F z (Vf c F j z)

theorem iter_start (G : Nat → Nat) (hm : ∀ a b, a ≤ b → G a ≤ G b) : ∀ k a b, a ≤ b → iterG G a k ≤ iterG G b k
  | 0, _, _, h => h
  | k + 1, a, b, h => hm _ _ (iter_start G hm k a b h)

theorem vf_mono (c : Nat) (F : Nat → Nat → Nat) (hF : ∀ y v, y ≤ F y v)
    (hm : ∀ y y' v v', y ≤ y' → v ≤ v' → F y v ≤ F y' v') : ∀ j y y', y ≤ y' → Vf c F j y ≤ Vf c F j y'
  | 0, _, _, _ => Nat.le_refl 0
  | j + 1, y, y', h => by
    have gm : ∀ a b, a ≤ b → F a (Vf c F j a) ≤ F b (Vf c F j b) := fun a b hab => hm _ _ _ _ hab (vf_mono c F hF hm j a b hab)
    have t : iterG (fun z => F z (Vf c F j z)) y (c * y) ≤ iterG (fun z => F z (Vf c F j z)) y' (c * y') :=
      Nat.le_trans (iter_start _ gm (c * y) y y' h)
        (LibAccLadPick.iter_mono _ (fun z => hF z _) y' _ _ (Nat.mul_le_mul_left c h))
    exact Nat.add_le_add t (vf_mono c F hF hm j _ _ t)

/-- **The chosen lower thresholds are bounded:** SL <= Vf (number of layers) x. -/
theorem sl_thr (n r c : Nat) (F : Nat → Nat → Nat) (hF : ∀ y v, y ≤ F y v)
    (hm : ∀ y y' v v', y ≤ y' → v ≤ v' → F y v ≤ F y' v') :
    ∀ (Ls : List Lay) (Q : Nat → Nat → Bool) (x : Nat), SL (thr n r c (GV c F) Ls Q x) ≤ Vf c F Ls.length x
  | [], _, _ => Nat.le_refl 0
  | (R, w, h) :: Ls, Q, x => by
    show lad (GV c F Ls.length) x (c * x) (kch n (tcL r Ls) c x (GV c F Ls.length) (rnext R w Q) + 1) +
      SL (thr n r c (GV c F) Ls _ _) ≤
      iterG (fun z => F z (Vf c F Ls.length z)) x (c * x) +
        Vf c F Ls.length (iterG (fun z => F z (Vf c F Ls.length z)) x (c * x))
    have t := lad_top (GV c F Ls.length) (fun z => hF z _) x (c * x)
      (kch n (tcL r Ls) c x (GV c F Ls.length) (rnext R w Q) + 1)
    exact Nat.add_le_add t (Nat.le_trans (sl_thr n r c F hF hm Ls _ _) (vf_mono c F hF hm _ _ _ t))

end LibAccThrBound

#print axioms LibAccThrBound.lo_ge
#print axioms LibAccThrBound.es_thr
#print axioms LibAccThrBound.ws_thr
#print axioms LibAccThrBound.iter_start
#print axioms LibAccThrBound.vf_mono
#print axioms LibAccThrBound.sl_thr
