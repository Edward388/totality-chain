/-
  T330 piece 2691. found/Pnp2691 -- H67 path (i), piece K6d-13t: the listing step done by prefix search.
  After the rounds ps, at most one circuit of R = RW n L L agrees with f on ps (Ec <= 1). Instead of listing R
  (Pnp2640.fill), the code of that circuit is found by the prefix search goS with the NP oracle PreL (Pnp2689,
  Pnp2690) on q = (ps, first point of ps), and one point is added: the first point of pts where the circuit with
  that code disagrees with f. good_tail: if ps is nonempty, its points have length n + 1 and Ec f R ps <= 1, then
  every good circuit of size s0 disagrees with f on a point of ps ++ [firstD f (toV L wS) d pts]. good_setS: the
  same for the circuit rounds of Pnp2688, so the whole good point set is computed by the circuits for HitL and PreL
  and simple steps.
    * InL_mem, mem_map', mem_app_inv, rightAll_inv, le1_eq, hd, hd_mem, wS, good_tail, QS, good_setS.
  CIC dependence: none.
-/
import found.Pnp2690
namespace Found.Pnp2691
set_option autoImplicit false
open Found.Pnp8 (InL)
open Found.Pnp9 (pow2)
open Found.Pnp679 (Circ rdW)
open Found.Pnp2512 (NG runN WFC)
open Found.Pnp2600 (votes)
open Found.Pnp2603 (GoodR)
open Found.Pnp2607 (filt rightAll)
open Found.Pnp2655 (pairsW)
open Found.Pnp2662 (len_iterP rightAll_of mem_filt)
open Found.Pnp2665 (RW CdW toV)
open Found.Pnp2679 (Qof)
open Found.Pnp2685 (ctrC ctrH)

theorem InL_mem (w : List Bool) : forall l : List (List Bool), InL w l -> List.Mem w l
  | [], h => nomatch h
  | _ :: l, Or.inl e => by rw [e]; exact .head _
  | _ :: l, Or.inr h => .tail _ (InL_mem w l h)

theorem mem_map' {A B : Type} (g : A -> B) (a : A) : forall l : List A, List.Mem a l -> List.Mem (g a) (l.map g)
  | _ :: _, .head _ => .head _
  | _ :: l, .tail _ h => .tail _ (mem_map' g a l h)

theorem mem_app_inv {A : Type} (a : A) : forall l r : List A, List.Mem a (l ++ r) -> List.Mem a l \/ List.Mem a r
  | [], _, h => Or.inr h
  | _ :: _, _, .head _ => Or.inl (.head _)
  | _ :: l, r, .tail _ h => by
    cases mem_app_inv a l r h with
    | inl h' => exact Or.inl (.tail _ h')
    | inr h' => exact Or.inr h'

theorem rightAll_inv (f : List Bool -> Bool) (V : Prod (List NG) Nat) : forall ps : List (List Bool),
    rightAll f ps V = true -> forall y, List.Mem y ps -> votes y V = f y
  | [], _, _, h => nomatch h
  | _ :: _, h, _, .head _ => (Found.Pnp2673.nx _ _).mp (Found.Pnp2665.and_l h)
  | _ :: ps, h, y, .tail _ hy => rightAll_inv f V ps (Found.Pnp2665.and_r h) y hy

theorem le1_eq {A : Type} (a b : A) : forall l : List A, l.length ≤ 1 -> List.Mem a l -> List.Mem b l -> a = b
  | [], _, h, _ => nomatch h
  | [_], _, ha, hb => by
    cases ha with
    | head => cases hb with
      | head => rfl
      | tail _ h => exact nomatch h
    | tail _ h => exact nomatch h
  | _ :: _ :: l, h, _, _ => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero l.length)

/-- The first point of ps (y0 if ps is empty). -/
def hd (ps : List (List Bool)) (y0 : List Bool) : List Bool :=
  match ps with
  | [] => y0
  | y :: _ => y

theorem hd_mem (y0 : List Bool) : forall ps : List (List Bool), ps ≠ [] -> List.Mem (hd ps y0) ps
  | [], h => absurd rfl h
  | _ :: _, _ => .head _

/-- The code found by the prefix search. -/
def wS (n L : Nat) (f : List Bool -> Bool) (ps : List (List Bool)) (y0 : List Bool) : List Bool :=
  Found.Pnp2690.goS (fun u k => Found.Pnp2689.PreL (Found.Pnp2689.pIn u k n L (Qof f (ps, hd ps y0)))) L []

/-- **One point after the rounds suffices.** -/
theorem good_tail (n s0 L : Nat) (hL : (2 * s0 + 1) * (n + 1 + s0) ≤ L) (f : List Bool -> Bool)
    (pts : List (List Bool)) (hpts : forall y, List.Mem y pts -> y.length = n + 1) (d y0 : List Bool)
    (hno2 : forall V, GoodR (n + 1) L V -> Exists fun y => List.Mem y pts /\ votes y V ≠ f y)
    (ps : List (List Bool)) (hne : ps ≠ []) (hpl : forall y, List.Mem y ps -> y.length = n + 1)
    (hg : Found.Pnp2641.Ec f (RW n L L) ps ≤ 1) :
    forall V, GoodR (n + 1) s0 V -> Exists fun y =>
      List.Mem y (ps ++ [Found.Pnp2640.firstD f (toV L (wS n L f ps y0)) d pts]) /\ votes y V ≠ f y := by
  intro V hV
  cases Found.Pnp2640.agree_or f V ps with
  | inr hd' =>
    obtain ⟨y, hy, hne'⟩ := hd'
    exact ⟨y, Found.Pnp2640.mem_app_l y ps _ hy, hne'⟩
  | inl hag =>
    obtain ⟨V', hV', heq⟩ := Found.Pnp2668.hallE_W n s0 L hL V hV
    have hag' : forall y, List.Mem y ps -> votes y V' = f y := fun y hy => by
      rw [heq y (hpl y hy)]; exact hag y hy
    obtain ⟨w, hw, ew⟩ := Found.Pnp2643.mem_map_inv (toV L) V' _ hV'
    have hy1 := hd_mem y0 ps hne
    have hra : rightAll f (ps ++ [hd ps y0]) V' = true := rightAll_of f V' _ (fun y hy => by
      cases mem_app_inv y ps _ hy with
      | inl h => exact hag' y h
      | inr h => cases h with
        | head => exact hag' _ hy1
        | tail _ h' => exact nomatch h')
    have hwG : InL w (Found.Pnp2607.filt (fun w => Found.Pnp2665.goodB n L (toV L w)) (Found.Pnp8.allBits L)) :=
      Found.Pnp2673.mem_InL w _ hw
    have hwC : InL w (CdW n L L f (ps, hd ps y0)) :=
      Found.Pnp2673.InL_filt_of _ w (by rw [ew]; exact hra) _ hwG
    have hwl : w.length = L := Found.Pnp8.allBits_len L w (Found.Pnp2665.InL_filt _ w _ hwG)
    have hS := Found.Pnp2690.pre_search n L f (ps, hd ps y0) ⟨w, hwl, hwC⟩
    have hS' : InL (wS n L f ps y0) (CdW n L L f (ps, hd ps y0)) := hS
    obtain ⟨hr1, hg1⟩ := Found.Pnp2673.InL_filt_inv _ _ _ hS'
    have hm1 : List.Mem (toV L (wS n L f ps y0)) (Found.Pnp2607.filt (rightAll f ps) (RW n L L)) :=
      mem_filt _ _ _ (rightAll_of f _ ps (fun y hy => rightAll_inv f _ _ hr1 y (Found.Pnp2640.mem_app_l y ps _ hy)))
        (mem_map' (toV L) _ _ (InL_mem _ _ hg1))
    have hm2 : List.Mem V' (Found.Pnp2607.filt (rightAll f ps) (RW n L L)) :=
      mem_filt _ _ _ (rightAll_of f V' ps hag') hV'
    have e1 : toV L (wS n L f ps y0) = V' := le1_eq _ _ _ hg hm1 hm2
    have hok := Found.Pnp2640.firstD_ok f V' d pts (hno2 V' (Found.Pnp2665.rw_good n L L V' hV'))
    refine ⟨Found.Pnp2640.firstD f (toV L (wS n L f ps y0)) d pts, Found.Pnp2640.mem_app_r _ ps _ (.head _), ?_⟩
    rw [e1, <- heq _ (hpts _ hok.1)]
    exact hok.2

/-- The circuit rounds followed by the one point from the prefix search. -/
def QS (n L l M c hh t0 : Nat) (f : List Bool -> Bool) (g : Nat -> List (List Bool)) (Cf : Nat -> Nat -> Prod Circ Nat)
    (y0 d : List Bool) (pts : List (List Bool)) : List (List Bool) :=
  Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (ctrC n L l M c hh f g Cf ps) y0 pts) t0 [] ++
    [Found.Pnp2640.firstD f (toV L (wS n L f
      (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (ctrC n L l M c hh f g Cf ps) y0 pts) t0 []) y0)) d pts]

/-- **The good point set from the circuit rounds and the prefix search.** -/
theorem good_setS (n k h E s0 L : Nat)
    (f : List Bool -> Bool) (pts : List (List Bool)) (hpts : forall y, List.Mem y pts -> y.length = n + 1)
    (hkh : k + 1 = (h + 1) + (h + 1)) (hN : pts.length * 2 ^ k < (E + 1) ^ (h + 1))
    (hno : forall (C : List NG) (o : Nat), WFC (n + 1) 0 C -> o < n + 1 + C.length -> C.length ≤ 3 + k * L + 3 * (h + 1) * k ->
      Exists fun y => List.Mem y pts /\ rdW (runN y C) o ≠ f y)
    (l c M kk hh t0 : Nat) (hc : 1 ≤ c) (ht : 1 ≤ t0)
    (hkk : kk + 1 = hh + hh) (hNN : (pairsW pts t0).length * 2 ^ kk < pow2 c ^ hh)
    (hM : ((2 ^ L) ^ l + 1) * pow2 c ≤ pow2 M)
    (hb : 2 * (pow2 c * pow2 c * 2) * E ^ l ≤ (E + 1) ^ l) (y0 d : List Bool)
    (hRl : (2 ^ L) ^ l ≤ 2 ^ t0) (hl : 2 * (pow2 c * pow2 c * 2) + 1 ≤ 2 ^ l)
    (hy0 : y0.length = n + 1) (hL : (2 * s0 + 1) * (n + 1 + s0) ≤ L)
    (hno2 : forall V, GoodR (n + 1) L V -> Exists fun y => List.Mem y pts /\ votes y V ≠ f y)
    (e : Found.Pnp3.PE) (Cf : Nat -> Nat -> Prod Circ Nat)
    (hC : Found.Pnp2682.CSpecB e n L l f M (Found.Pnp2684.qlen n t0 + 1) Cf) (hne : pts ≠ []) :
    Exists fun g : Nat -> List (List Bool) => (QS n L l M c hh t0 f g Cf y0 d pts).length = t0 + 1 /\
      forall V, GoodR (n + 1) s0 V -> Exists fun y => List.Mem y (QS n L l M c hh t0 f g Cf y0 d pts) /\ votes y V ≠ f y := by
  have hRle : (RW n L L).length ^ l ≤ (2 ^ L) ^ l := Found.Pnp2670.pow_mono _ _ (Found.Pnp2670.rw_len n L L) l
  obtain ⟨g, hgl, hg⟩ := Found.Pnp2687.approx_oneL n L k h E (RW n L L) (fun V hV => Found.Pnp2665.rw_good n L L V hV) f pts
    hpts hkh hN hno l L c M kk hh t0 hc (CdW n L L f) (Found.Pnp2665.cd_cnt n L L f) (Found.Pnp2665.cd_len n L L f)
    (Found.Pnp2665.cd_flat n L L f) hkk hNN (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hRle)) hM) hb y0
    (Nat.le_trans hRle hRl) hl
  refine ⟨g, ?_⟩
  have hre := Found.Pnp2685.rounds_eq e n L l M c hh t0 f g Cf hC hgl pts hpts hne y0
  unfold QS
  rw [hre]
  have hg' : Found.Pnp2641.Ec f (RW n L L) (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (ctrH n L l M c hh f g ps) y0 pts) t0 []) ≤ 1 := hg
  generalize hps : Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (ctrH n L l M c hh f g ps) y0 pts) t0 [] = ps at hg'
  have hall_len : forall y, List.Mem y ps -> y.length = n + 1 := fun y hy => by
    rw [<- hps] at hy
    exact Found.Pnp2667.iterP_amin (fun y : List Bool => y.length = n + 1) _ y0 hy0 pts hpts t0 [] (fun _ h => nomatch h) y hy
  have hlen : ps.length = t0 := by
    rw [<- hps, len_iterP]
    exact Nat.zero_add t0
  have hpne : ps ≠ [] := fun e0 => by
    rw [e0] at hlen
    have h0 : t0 = 0 := hlen.symm
    rw [h0] at ht
    exact Nat.not_succ_le_zero 0 ht
  refine ⟨?_, good_tail n s0 L hL f pts hpts d y0 hno2 ps hpne hall_len hg'⟩
  rw [Found.Pnp2557.len_app, hlen]
  rfl

end Found.Pnp2691

#print axioms Found.Pnp2691.InL_mem
#print axioms Found.Pnp2691.mem_map'
#print axioms Found.Pnp2691.mem_app_inv
#print axioms Found.Pnp2691.rightAll_inv
#print axioms Found.Pnp2691.le1_eq
#print axioms Found.Pnp2691.hd_mem
#print axioms Found.Pnp2691.good_tail
#print axioms Found.Pnp2691.good_setS
