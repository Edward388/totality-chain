/-
  T330 generated piece Sl3389 (gen_seedless.py from found/Pnp3389, seedless count of Pnp3613/Pnp3614). found/Sl3389 -- H67 route (i), near-linear decider, step (c4g-5): the step loop stays in its domain.
  A generic invariant lemma: if every state with Q gives a step input in P, has length at most L, and its step again has
  Q, and pe e (L + 1) <= m, then GoodF of Pnp3366 holds along any bit list (good_inv). For the scan step stepH of Pnp3385
  the invariant QS says that the state is stS bc by y C it with the fixed context and items, bc <= M + 1, |by| <= k and
  |y| = k; it is kept by every step (step_QS: the count is at most M by cntB_le, nxR keeps the length) and bounds the
  state length by LS (len_QS). So the hypothesis GoodF of round_run holds for stepH from the start state (good_stepH).
    * good_inv, len_nxR, QS, LS, len_QS, step_QS, good_stepH.
  CIC dependence: none.
-/
import found.Sl3386
import found.Pnp3366
import found.Pnp3614
namespace Found.Sl3389
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr tr_len)
open Found.Pnp614 (cList)
open Found.Pnp3 (PE pe pe_mono)
open Found.Pnp3366 (GoodF)
open Found.Pnp3379 (cSP)
open Found.Pnp3614 (itemM)
open Found.Pnp3384 (nxR)
open Found.Sl3385 (stS stepH stepH_val StIn)
open Found.Pnp3112 (seedL)
open Found.Pnp2646 (cntB)
open Found.Owf140 (enc_len)

/-- **an invariant along the steps gives GoodF.** -/
theorem good_inv (P Q : List Bool -> Prop) (e : PE) (h : List Bool -> List Bool) (m L : Nat)
    (hq : forall v b, Q v -> P (b :: v) /\ Q (h (b :: v))) (hl : forall v, Q v -> v.length <= L)
    (hm : pe e (L + 1) <= m) : forall (l : List Bool) (v : List Bool), Q v -> GoodF P e h m L v l
  | [], _, _ => True.intro
  | b :: l, v, hv =>
    ⟨(hq v b hv).1, Nat.le_trans (pe_mono _ _ (Nat.succ_le_succ (hl v hv)) e) hm, hl v hv,
      hl _ (hq v b hv).2, good_inv P Q e h m L hq hl hm l _ (hq v b hv).2⟩

theorem len_nxR (y : List Bool) : (nxR y).length = y.length := by
  show (Found.Pnp2184.revT (Found.Owf308.inc (Found.Pnp2184.revT y))).length = y.length
  rw [Found.Pnp2184.revT_val, Found.Pnp2184.len_rvO, Found.Owf308.inc_len, Found.Pnp2184.revT_val,
    Found.Pnp2184.len_rvO]
  rfl

/-- the scan invariant. -/
def QS (C it : List Bool) (M k : Nat) (v : List Bool) : Prop :=
  Exists fun bc : Nat => Exists fun by_ : List Bool => Exists fun y : List Bool =>
    v = stS bc by_ y C it /\ bc <= M + 1 /\ by_.length <= k /\ y.length = k

/-- the state length bound. -/
def LS (C it : List Bool) (M k : Nat) : Nat :=
  (M + 1) + (M + 1) + 2 + (k + k + 2 + (k + k + 2 + (C.length + C.length + 2 + (it.length + it.length + 2 + 0))))

theorem len_QS (C it : List Bool) (M k : Nat) (v : List Bool) (hv : QS C it M k v) : v.length <= LS C it M k := by
  have ⟨bc, by_, y, he, hb, hy, hk⟩ := hv
  rw [he]
  show (enc (tr bc) (enc by_ (enc y (enc C (enc it []))))).length <= _
  rw [enc_len, enc_len, enc_len, enc_len, enc_len, tr_len, hk]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hb hb) 2)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hy hy) 2) (Nat.le_refl _))

theorem step_QS (n L l hh M k : Nat) (g : Nat -> List (List Bool)) (P : List (Prod (List Bool) Bool)) (v : List Bool)
    (b : Bool) (hv : QS (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) M k v) :
    StIn (b :: v) /\ QS (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) M k (stepH (b :: v)) := by
  have ⟨bc, by_, y, he, hb, hy, hk⟩ := hv
  rw [he]
  refine ⟨⟨n, L, l, hh, M, g, P, b, bc, by_, y, rfl⟩, ?_⟩
  rw [stepH_val]
  have hc := Found.Pnp2646.cntB_le (Found.Pnp3614.ansP n L l M hh g (P ++ [(y, b)])) M
  cases Nat.ble bc (cntB (Found.Pnp3614.ansP n L l M hh g (P ++ [(y, b)])) M) with
  | true => exact ⟨bc, by_, nxR y, rfl, hb, hy, (len_nxR y).trans hk⟩
  | false => exact ⟨_, y, nxR y, rfl, Nat.le_trans hc (Nat.le_succ M), Nat.le_of_eq hk, (len_nxR y).trans hk⟩

/-- **GoodF for the scan step from the start state.** -/
theorem good_stepH (n L l hh M k : Nat) (g : Nat -> List (List Bool)) (P : List (Prod (List Bool) Bool)) (e : PE)
    (m : Nat) (hm : pe e (LS (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) M k + 1) <= m)
    (y0 : List Bool) (hy0 : y0.length = k) (bs : List Bool) :
    GoodF StIn e stepH m (LS (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) M k)
      (stS (M + 1) [] y0 (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M))) bs :=
  good_inv StIn (QS (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) M k) e stepH m _
    (fun v b hv => step_QS n L l hh M k g P v b hv) (len_QS _ _ M k) hm bs _
    ⟨M + 1, [], y0, rfl, Nat.le_refl _, Nat.zero_le k, hy0⟩

end Found.Sl3389

#print axioms Found.Sl3389.good_inv
#print axioms Found.Sl3389.len_nxR
#print axioms Found.Sl3389.len_QS
#print axioms Found.Sl3389.step_QS
#print axioms Found.Sl3389.good_stepH
