/-
  T330 piece 603. found/Pnp603 -- the work of the counting algorithm on the IMP-style trees (route W,
  algorithmic side: Impagliazzo, Matthews and Paturi 2012, Section 3: every level costs at most
  2 * 2^(D n) calls on at most L n variables, the base is the branching search).

  workQS counts the leaves of the branching searches that Pnp600.cntQS runs. A leaf of the tree at
  a restriction with L n stars has at most L n free variables below n (stars_ext, stars_fill). Let
  W t m be monotone in m with 2 Bk k m <= W 0 m and 2 * 2^(D m) * W t (L m) <= W (t+1) m. If
  L m + D m = m and 64 q (k+1) L m <= D m for all m, and m + 1 <= q^(k+1) for the leaf bound M,
  then for every layered circuit f of depth t on n <= N variables with leaf terms Ok n k and at
  most M leaf DNFs,
      workQS ... t b f n <= W t n                                             (work_leQ),
  by Pnp601.sumQT_le, Pnp602.star_leavesG, Pnp598.layerQ (the invariant passes to the leaves) and
  Pnp526.costN_le.
    * workQS;
    * stars_ext, stars_fill, totL_map, work_leQ.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp602
import found.Pnp600

namespace Found.Pnp603

open Found.Pnp333 (Bk)
open Found.Pnp335 (Ext)
open Found.Pnp337 (Term DNF negT len_negT)
open Found.Pnp339 (DT vs)
open Found.Pnp365 (get vecFrom vec_get)
open Found.Pnp366 (stars)
open Found.Pnp369 (vk_sound)
open Found.Pnp383 (LC)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT)
open Found.Pnp439 (BL)
open Found.Pnp446 (fullP)
open Found.Pnp461 (pre)
open Found.Pnp469 (Ok pre_allT lv_pre cst_negT)
open Found.Pnp471 (UM fill fill_vk)
open Found.Pnp472 (bl_len)
open Found.Pnp478 (sumL)
open Found.Pnp509 (sum_le sum_mul)
open Found.Pnp526 (costN costN_le)
open Found.Pnp572 (seqQ)
open Found.Pnp591 (sumQT)
open Found.Pnp594 (totL)
open Found.Pnp596 (gV selQ selQ_mem)
open Found.Pnp598 (nxQ layerQ)
open Found.Pnp599 (fill_len)
open Found.Pnp601 (sumQT_le)
open Found.Pnp602 (star_leavesG)

/-- The leaves of the branching searches run by cntQS. -/
def workQS (k fuel : Nat) (L D : Nat -> Nat) : Nat -> Bool -> LC -> Nat -> Nat
  | 0, _, f, n => costN n [] f
  | t + 1, b, f, n => sumL (fun bs => sumQT (fun Ts s => workQS k fuel L D t b (nxQ t b f n Ts s) (stars (vecFrom s 0 n)))
      k fuel (lvD (pre (t + 1) b f)) []
      (get (fill (selQ (fun _ => DT.leaf false) k fuel (lvD (pre (t + 1) b f)) (L n) (D n)) bs))) (BL (D n))

/-- An extension has no more free variables. -/
theorem stars_ext (rho sigma : Nat -> Option Bool) (he : Ext rho sigma) :
    forall (n s : Nat), stars (vecFrom sigma s n) <= stars (vecFrom rho s n)
  | 0, _ => Nat.le_refl 0
  | n + 1, s => by
    show stars (sigma s :: vecFrom sigma (s + 1) n) <= stars (rho s :: vecFrom rho (s + 1) n)
    have ih := stars_ext rho sigma he n (s + 1)
    cases er : rho s with
    | some b =>
      have es : sigma s = some b := he s b er
      rw [es]
      exact ih
    | none =>
      cases sigma s with
      | some _ => exact Nat.le_trans ih (Nat.le_succ _)
      | none => exact Nat.succ_le_succ ih

theorem stars_fill (l d : Nat) (u bs : List Bool) (hu : u ∈ UM l d) (hb : bs ∈ BL d) :
    stars (vecFrom (get (fill u bs)) 0 (l + d)) = l := by
  have e := vec_get (fill u bs)
  rw [fill_len l d u bs hu hb] at e
  rw [e]
  exact (vk_sound (l + d) l _ (fill_vk l d u bs hu (bl_len d bs hb))).2

theorem totL_map (h : (Nat -> Option Bool) -> DT) (k fuel : Nat) (Ds : List DNF) (u : List Bool) :
    forall B : List (List Bool),
      totL h k fuel Ds (B.map (fill u)) = sumL (fun bs => (fullP (seqQ h k fuel Ds (get (fill u bs)))).length) B
  | [] => rfl
  | bs :: B => by
    show (fullP (seqQ h k fuel Ds (get (fill u bs)))).length + totL h k fuel Ds (B.map (fill u)) = _
    rw [totL_map h k fuel Ds u B]
    rfl

theorem mul_comm' (a b : Nat) : a * b = b * a := Nat.mul_comm a b

/-- The work of the counting algorithm is at most W. -/
theorem work_leQ (k fuel N M q : Nat) (L D : Nat -> Nat) (W : Nat -> Nat -> Nat)
    (hLD : forall m, L m + D m = m) (hfu : N <= fuel) (hq1 : 1 <= q) (hq : M + 1 <= q ^ (k + 1))
    (hd : forall m, 2 * (q * ((k + 1) * 4 * 2) * 2 * (2 * L m)) <= D m)
    (hW0 : forall m, Bk k m + Bk k m <= W 0 m) (hmono : forall t m m', m <= m' -> W t m <= W t m')
    (hstep : forall t m, 2 * 2 ^ (D m) * W t (L m) <= W (t + 1) m) :
    forall (t : Nat) (b : Bool) (f : LC) (n : Nat), n <= N -> Lay t b f -> AllT (Ok n k) f ->
      (lvD f).length <= M -> workQS k fuel L D t b f n <= W t n
  | 0, b, f, n, _, hl, hO, _ => by
    refine Nat.le_trans (costN_le n k [] (fun c hc => nomatch hc) (fun c hc => nomatch hc) b f hl
      (fun D' hD' u hu => ⟨(hO D' hD' u hu).1, (hO D' hD' u hu).2.1, Nat.le_succ_of_le (hO D' hD' u hu).2.2⟩)) ?_
    exact hW0 n
  | t + 1, b, f, n, hn, hl, hO, hM => by
    have hOp := pre_allT n k (t + 1) b f hO
    have hDs : forall D', D' ∈ lvD (pre (t + 1) b f) -> forall u, u ∈ D' -> forall x, x ∈ vs u -> x < n :=
      fun D' hD' u hu x hx => (hOp D' hD' u hu).2.1 x hx
    have hu := selQ_mem (fun _ => DT.leaf false) k fuel (lvD (pre (t + 1) b f)) (L n) (D n)
    -- each restriction: the sum over the leaves is at most W t (L n) times the leaves
    have hbs : forall bs, bs ∈ BL (D n) ->
        sumQT (fun Ts s => workQS k fuel L D t b (nxQ t b f n Ts s) (stars (vecFrom s 0 n))) k fuel
          (lvD (pre (t + 1) b f)) [] (get (fill (selQ (fun _ => DT.leaf false) k fuel (lvD (pre (t + 1) b f)) (L n) (D n)) bs)) <=
        (fullP (seqQ (fun _ => DT.leaf false) k fuel (lvD (pre (t + 1) b f))
          (get (fill (selQ (fun _ => DT.leaf false) k fuel (lvD (pre (t + 1) b f)) (L n) (D n)) bs)))).length * W t (L n) := by
      intro bs hb
      rw [mul_comm']
      refine sumQT_le _ n k fuel (W t (L n)) (Nat.le_trans hn hfu) _ _ hDs (fun sigma Ts hs hF hT => ?_)
      have hS : AllT (Found.Pnp391.InS (fun x => x < n)) f := fun D' hD' u hu => (hO D' hD' u hu).2.1
      have hq' := layerQ k t n b f hl Ts hT hS sigma hF (fun _ => false)
      have hst : stars (vecFrom sigma 0 n) <= L n := by
        have h1 := stars_ext _ sigma hs n 0
        have e := stars_fill (L n) (D n) _ bs hu hb
        rw [hLD n] at e
        rw [e] at h1
        exact h1
      have hsN : stars (vecFrom sigma 0 n) <= N := Nat.le_trans hst (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_of_eq (hLD n))) hn)
      exact Nat.le_trans (work_leQ k fuel N M q L D W hLD hfu hq1 hq hd hW0 hmono hstep t b _ _ hsN hq'.1 hq'.2.1
        (Nat.le_trans hq'.2.2.1 hM)) (hmono t _ _ hst)
    show sumL (fun bs => sumQT (fun Ts s => workQS k fuel L D t b (nxQ t b f n Ts s) (stars (vecFrom s 0 n)))
      k fuel (lvD (pre (t + 1) b f)) []
      (get (fill (selQ (fun _ => DT.leaf false) k fuel (lvD (pre (t + 1) b f)) (L n) (D n)) bs))) (BL (D n)) <= _
    refine Nat.le_trans (sum_le _ _ (BL (D n)) hbs) (Nat.le_trans (Nat.le_of_eq (sum_mul _ (W t (L n)) (BL (D n)))) ?_)
    have hlv : totL (fun _ => DT.leaf false) k fuel (lvD (pre (t + 1) b f))
        (gV (D n) (selQ (fun _ => DT.leaf false) k fuel (lvD (pre (t + 1) b f)) (L n) (D n))) <= 2 * 2 ^ (D n) := by
      refine star_leavesG (fun _ => DT.leaf false) (fun _ => ⟨false, rfl⟩) k fuel _ (L n) (D n) (k + 1) q
        (fun D' hD' u hu => (hOp D' hD' u hu).1)
        (fun D' hD' u hu x hx => by rw [hLD n]; exact hDs D' hD' u hu x hx)
        (fun D' hD' u hu => Nat.le_succ_of_le (hOp D' hD' u hu).2.2)
        (Nat.succ_le_succ (Nat.zero_le k)) hq1 ?_ (hd n)
      rw [lv_pre]
      exact Nat.le_trans (Nat.succ_le_succ hM) hq
    have e2 : totL (fun _ => DT.leaf false) k fuel (lvD (pre (t + 1) b f))
        (gV (D n) (selQ (fun _ => DT.leaf false) k fuel (lvD (pre (t + 1) b f)) (L n) (D n))) =
        sumL (fun bs => (fullP (seqQ (fun _ => DT.leaf false) k fuel (lvD (pre (t + 1) b f))
          (get (fill (selQ (fun _ => DT.leaf false) k fuel (lvD (pre (t + 1) b f)) (L n) (D n)) bs)))).length) (BL (D n)) :=
      totL_map _ k fuel _ _ (BL (D n))
    rw [← e2]
    exact Nat.le_trans (Nat.mul_le_mul_right _ hlv) (hstep t n)

end Found.Pnp603

#print axioms Found.Pnp603.stars_ext
#print axioms Found.Pnp603.stars_fill
#print axioms Found.Pnp603.totL_map
#print axioms Found.Pnp603.mul_comm'
#print axioms Found.Pnp603.work_leQ
