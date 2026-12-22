/-
  T330 piece 2542. found/Pnp2542 -- W37 attack (pp), step 5b: depth-2 MOD_6 with top set {0} and bottom fan-in d does
  not compute AND_n (W53 for bounded bottom fan-in).
  Walls avoided: W53 (Pnp2524.zero_hard) when the bottom MOD_6 gates read at most d literals; Tardos-Barrington 1998
  (original checked). The two hypotheses of Pnp2540.tb_main are proved for the bottom gates gvF of Pnp2497:
  (1) the F_3 representation topL of the mod-3 count has degree at most d + 2 (deg_topL: parity part degree <= d,
  count part degree 1, the OR combination multiplies them); (2) on block inputs every position depends on one block
  index only (ck, inp_dep), so a gate with at most d literals reads at most d of the d + 1 block indices and misses one
  (miss, a pigeonhole by finite removal), hence is independent of it (ind_gate). With
  ((d + 2) + (d + 2)) 2^(d+1) < s and (d + 1) s <= n, no such formula with any constant k0 computes AND_n (tb_mod6).
    * cnt_indL, cE, deg_pF, deg_cL, deg_cK, deg_gF, FanL, deg_gFs, deg_topL, sum_topL, gts, sum_gts, ck, inp_dep,
      NotIn, memB, rmK, beq_eq, beq_self, beq_ne, notin_of_mem, len_rmK, rm_ne, notin_rm, miss, setv_ne, AgreeL,
      cnt_cong, gv_cong, cks, len_cks, agree_set, agree_ext, ind_gate, all_ind, tb_mod6.
  CIC dependence: none.
-/
import found.Pnp2540
import found.Pnp2497
import lib.Semi
namespace Found.Pnp2542
set_option autoImplicit false
open Found.Pnp2466
open Found.Pnp2466.Z3
open Found.Pnp2467 (prodL xorS)
open Found.Pnp2468 (ind indL andB shx VL)
open Found.Pnp2469 (E scale sumF chiE)
open Found.Pnp2496 (Lit)
open Found.Pnp2497 (BGF gvF cntF lvF pF cL litC cK gF gFs topL VG3 sumB cz cz_add sum_gFs z_one)
open Found.Pnp2519 (ltB)
open Found.Pnp2528 (cnt cnt_xor cnt_ind cnt_nil)
open Found.Pnp2530 (sumH AllInd Ext Indep setv)
open Found.Pnp2532 (DegL deg_mono deg_app deg_prod deg_scale)
open Found.Pnp2534 (xinC)
open Found.Pnp2536 (cv inp)
open Found.Pnp2540 (top6 comp tb_main)

theorem cnt_indL (n : Nat) : forall L : List (Prod Bool Nat), cnt n (indL L) <= L.length
  | [] => by show cnt n (fun _ => false) <= 0; rw [cnt_nil]; exact Nat.le_refl 0
  | l :: L => by
    show cnt n (xorS (ind l.2) (indL L)) <= L.length + 1
    exact Nat.le_trans (cnt_xor n _ _) (by rw [Nat.add_comm L.length 1]; exact Nat.add_le_add (cnt_ind n l.2) (cnt_indL n L))

theorem cE (n d : Nat) : cnt n E <= d := by show cnt n (fun _ => false) <= d; rw [cnt_nil]; exact Nat.zero_le d

theorem deg_pF (n d : Nat) (g : BGF) (hg : g.1.length <= d) : DegL n d (pF g) :=
  ⟨cE n d, Nat.le_trans (cnt_indL n g.1) hg, trivial⟩

theorem deg_cL (n : Nat) : forall L : List Lit, DegL n 1 (cL L)
  | [] => trivial
  | l :: L => by
    show DegL n 1 (litC l ++ cL L)
    exact deg_app n 1 _ _ ⟨cE n 1, cnt_ind n l.2, trivial⟩ (deg_cL n L)

theorem deg_cK (n : Nat) (g : BGF) : DegL n 1 (cK g) := ⟨cE n 1, deg_cL n g.1⟩

theorem deg_gF (n d : Nat) (g : BGF) (hg : g.1.length <= d) : DegL n (d + 2) (gF g) := by
  show DegL n (d + 2) (pF g ++ prodL (cK g) (cK g) ++ scale a2 (prodL (pF g) (prodL (cK g) (cK g))))
  refine deg_app n _ _ _ (deg_app n _ _ _ (deg_mono n (Nat.le_add_right d 2) _ (deg_pF n d g hg)) ?_) ?_
  · exact deg_mono n (Nat.le_add_left 2 d) _ (deg_prod n 1 1 _ _ (deg_cK n g) (deg_cK n g))
  · exact deg_scale n _ a2 _ (deg_prod n d 2 _ _ (deg_pF n d g hg) (deg_prod n 1 1 _ _ (deg_cK n g) (deg_cK n g)))

def FanL (d : Nat) : List BGF -> Prop
  | [] => True
  | g :: G => g.1.length <= d /\ FanL d G

theorem deg_gFs (n d : Nat) : forall G : List BGF, FanL d G -> DegL n (d + 2) (gFs G)
  | [], _ => trivial
  | g :: G, h => by
    show DegL n (d + 2) (gF g ++ gFs G)
    exact deg_app n _ _ _ (deg_gF n d g h.1) (deg_gFs n d G h.2)

theorem deg_topL (n d : Nat) (G : List BGF) (k0 : Nat) (h : FanL d G) : DegL n (d + 2) (topL G k0) :=
  ⟨cE n (d + 2), deg_gFs n d G h⟩

theorem sum_topL (n : Nat) (x : Nat -> Bool) (G : List BGF) (k0 : Nat) (hv : VG3 n G) :
    sumF n (topL G k0) x = cz (k0 + sumB x G) := by
  show zadd (zmul (cz k0) (Found.Pnp2468.chiF n E x)) (sumF n (gFs G) x) = _
  rw [chiE, z_one, sum_gFs n x G hv, cz_add]

/-- The bottom gates as functions. -/
def gts : List BGF -> List ((Nat -> Bool) -> Bool)
  | [] => []
  | g :: G => gvF g :: gts G

theorem sum_gts (x : Nat -> Bool) : forall G : List BGF, sumH x (gts G) = sumB x G
  | [] => rfl
  | g :: G => by
    show cond (gvF g x) (sumH x (gts G) + 1) (sumH x (gts G)) = cond (gvF g x) (sumB x G + 1) (sumB x G)
    rw [sum_gts x G]

/-- The block index that position v follows. -/
def ck (s : Nat) : Nat -> List (Nat -> Bool) -> Nat -> Nat
  | _, [], _ => 0
  | o, _ :: ys, v => cond (ltB v (o + s)) 0 (ck s (o + s) ys v + 1)

theorem inp_dep (s : Nat) : forall (ys : List (Nat -> Bool)) (o v : Nat) (e e' : Nat -> Bool), e (ck s o ys v) = e' (ck s o ys v) ->
    xinC s o (cv s o ys e) (fun _ => true) v = xinC s o (cv s o ys e') (fun _ => true) v
  | [], _, _, _, _, _ => rfl
  | y :: ys, o, v, e, e', h => by
    show cond (ltB v (o + s)) (y (v - o) || e 0) (xinC s (o + s) (cv s (o + s) ys (shx e)) (fun _ => true) v) =
      cond (ltB v (o + s)) (y (v - o) || e' 0) (xinC s (o + s) (cv s (o + s) ys (shx e')) (fun _ => true) v)
    have hc : ck s o (y :: ys) v = cond (ltB v (o + s)) 0 (ck s (o + s) ys v + 1) := rfl
    rw [hc] at h
    cases hb : ltB v (o + s) with
    | true =>
      rw [hb] at h
      have h0 : e 0 = e' 0 := h
      show (y (v - o) || e 0) = (y (v - o) || e' 0); rw [h0]
    | false =>
      rw [hb] at h
      exact inp_dep s ys (o + s) v (shx e) (shx e') h

def NotIn (i : Nat) : List Nat -> Prop
  | [] => True
  | j :: js => (j = i -> False) /\ NotIn i js

def memB (k : Nat) : List Nat -> Bool
  | [] => false
  | j :: js => Found.Pnp2530.beqN j k || memB k js

def rmK (k : Nat) : List Nat -> List Nat
  | [] => []
  | j :: js => cond (Found.Pnp2530.beqN j k) (rmK k js) (j :: rmK k js)

theorem beq_eq : forall a b : Nat, Found.Pnp2530.beqN a b = true -> a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg Nat.succ (beq_eq a b h)

theorem beq_self : forall a : Nat, Found.Pnp2530.beqN a a = true
  | 0 => rfl
  | a + 1 => beq_self a

theorem beq_ne (a b : Nat) (h : a = b -> False) : Found.Pnp2530.beqN a b = false := by
  cases e : Found.Pnp2530.beqN a b with
  | false => rfl
  | true => exact absurd (beq_eq a b e) h

theorem notin_of_mem (k : Nat) : forall js : List Nat, memB k js = false -> NotIn k js
  | [], _ => trivial
  | j :: js, h => by
    have h' : (Found.Pnp2530.beqN j k || memB k js) = false := h
    cases e : Found.Pnp2530.beqN j k with
    | true => rw [e] at h'; exact Bool.noConfusion h'
    | false =>
      rw [e] at h'
      exact ⟨fun hj => by rw [hj, beq_self] at e; exact Bool.noConfusion e, notin_of_mem k js h'⟩

theorem len_rmK (k : Nat) : forall js : List Nat, (rmK k js).length <= js.length
  | [] => Nat.le_refl 0
  | j :: js => by
    show (cond (Found.Pnp2530.beqN j k) (rmK k js) (j :: rmK k js)).length <= js.length + 1
    cases Found.Pnp2530.beqN j k with
    | true => exact Nat.le_succ_of_le (len_rmK k js)
    | false => exact Nat.succ_le_succ (len_rmK k js)

theorem rm_ne (k : Nat) : forall js : List Nat, memB k js = true -> (rmK k js).length + 1 <= js.length
  | [], h => Bool.noConfusion h
  | j :: js, h => by
    show (cond (Found.Pnp2530.beqN j k) (rmK k js) (j :: rmK k js)).length + 1 <= js.length + 1
    have h' : (Found.Pnp2530.beqN j k || memB k js) = true := h
    cases e : Found.Pnp2530.beqN j k with
    | true => exact Nat.succ_le_succ (len_rmK k js)
    | false =>
      rw [e] at h'
      exact Nat.succ_le_succ (rm_ne k js h')

theorem notin_rm (k i : Nat) (hik : i = k -> False) : forall js : List Nat, NotIn i (rmK k js) -> NotIn i js
  | [], _ => trivial
  | j :: js, h => by
    have h' : NotIn i (cond (Found.Pnp2530.beqN j k) (rmK k js) (j :: rmK k js)) := h
    cases e : Found.Pnp2530.beqN j k with
    | true =>
      rw [e] at h'
      exact ⟨fun hj => hik (hj ▸ (beq_eq j k e)), notin_rm k i hik js h'⟩
    | false =>
      rw [e] at h'
      exact ⟨h'.1, notin_rm k i hik js h'.2⟩

/-- **Pigeonhole: fewer than k indices miss some i < k.** -/
theorem miss : forall (k : Nat) (js : List Nat), js.length < k -> Exists fun i => i < k /\ NotIn i js
  | 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | k + 1, js, h => by
    cases e : memB k js with
    | false => exact ⟨k, Nat.lt_succ_self k, notin_of_mem k js e⟩
    | true =>
      have hl : (rmK k js).length < k := Nat.lt_of_succ_lt_succ (Nat.lt_of_le_of_lt (rm_ne k js e) h)
      have ⟨i, hi, hn⟩ := miss k (rmK k js) hl
      exact ⟨i, Nat.lt_succ_of_lt hi, notin_rm k i (fun hk => Nat.lt_irrefl k (hk ▸ hi)) js hn⟩

theorem setv_ne (i : Nat) (b : Bool) (y : Nat -> Bool) (j : Nat) (h : j = i -> False) : setv i b y j = y j := by
  show cond (Found.Pnp2530.beqN j i) b (y j) = y j
  rw [beq_ne j i h]; rfl

def AgreeL (x x' : Nat -> Bool) : List Lit -> Prop
  | [] => True
  | l :: L => x l.2 = x' l.2 /\ AgreeL x x' L

theorem cnt_cong (x x' : Nat -> Bool) : forall L : List Lit, AgreeL x x' L -> cntF x L = cntF x' L
  | [], _ => rfl
  | l :: L, h => by
    show cond (cond l.1 (x l.2) (!(x l.2))) (cntF x L + 1) (cntF x L) =
      cond (cond l.1 (x' l.2) (!(x' l.2))) (cntF x' L + 1) (cntF x' L)
    rw [h.1, cnt_cong x x' L h.2]

theorem gv_cong (x x' : Nat -> Bool) (g : BGF) (h : AgreeL x x' g.1) : gvF g x = gvF g x' := by
  show (Found.Pnp2496.par (g.2 + cntF x g.1) || Found.Pnp2493.nzB (Found.Pnp2496.m3 (g.2 + cntF x g.1))) =
    (Found.Pnp2496.par (g.2 + cntF x' g.1) || Found.Pnp2493.nzB (Found.Pnp2496.m3 (g.2 + cntF x' g.1)))
  rw [cnt_cong x x' g.1 h]

def cks (s : Nat) (ys : List (Nat -> Bool)) : List Lit -> List Nat
  | [] => []
  | l :: L => ck s 0 ys l.2 :: cks s ys L

theorem len_cks (s : Nat) (ys : List (Nat -> Bool)) : forall L : List Lit, (cks s ys L).length = L.length
  | [] => rfl
  | _ :: L => congrArg Nat.succ (len_cks s ys L)

theorem agree_set (s : Nat) (ys : List (Nat -> Bool)) (i : Nat) (b : Bool) (e : Nat -> Bool) :
    forall L : List Lit, NotIn i (cks s ys L) -> AgreeL (inp s ys (setv i b e)) (inp s ys e) L
  | [], _ => trivial
  | l :: L, h => ⟨inp_dep s ys 0 l.2 _ _ (setv_ne i b e _ h.1), agree_set s ys i b e L h.2⟩

theorem agree_ext (s : Nat) (ys : List (Nat -> Bool)) (y z : Nat -> Bool) (hyz : forall j, y j = z j) :
    forall L : List Lit, AgreeL (inp s ys y) (inp s ys z) L
  | [] => trivial
  | l :: L => ⟨inp_dep s ys 0 l.2 _ _ (hyz _), agree_ext s ys y z hyz L⟩

theorem ind_gate (s d : Nat) (ys : List (Nat -> Bool)) (g : BGF) (hg : g.1.length <= d) :
    Ext (fun e => gvF g (inp s ys e)) /\ Exists fun i => i < d + 1 /\ Indep i (fun e => gvF g (inp s ys e)) := by
  refine ⟨fun y z h => gv_cong _ _ g (agree_ext s ys y z h g.1), ?_⟩
  have ⟨i, hi, hn⟩ := miss (d + 1) (cks s ys g.1) (by rw [len_cks]; exact Nat.lt_succ_of_le hg)
  exact ⟨i, hi, fun e b => gv_cong _ _ g (agree_set s ys i b e g.1 hn)⟩

theorem all_ind (s d : Nat) (ys : List (Nat -> Bool)) : forall G : List BGF, FanL d G -> AllInd (d + 1) (comp s ys (gts G))
  | [], _ => trivial
  | g :: G, h => ⟨ind_gate s d ys g h.1, all_ind s d ys G h.2⟩

/-- **Depth-2 MOD_6 with top set {0} and bottom fan-in d does not compute AND_n** once
    ((d + 2) + (d + 2)) 2^(d+1) < s and (d + 1) s <= n. -/
theorem tb_mod6 (n d s k0 : Nat) (G : List BGF) (hf : FanL d G) (hv : VG3 n G)
    (hs : ((d + 2) + (d + 2)) * 2 ^ (d + 1) < s) (hn : (d + 1) * s <= n)
    (h : forall x : Nat -> Bool, top6 (k0 + sumB x G) = andB n x) : False :=
  tb_main n s (d + 2) (d + 1) (topL G k0) (deg_topL n d G k0 hf) hs (Nat.succ_le_succ (Nat.zero_le d)) hn k0 (gts G)
    (fun x => by rw [sum_topL n x G k0 hv, sum_gts])
    (fun ys _ => all_ind s d ys G hf)
    (fun x => by rw [sum_gts]; exact h x)

end Found.Pnp2542

#print axioms Found.Pnp2542.cnt_indL
#print axioms Found.Pnp2542.cE
#print axioms Found.Pnp2542.deg_pF
#print axioms Found.Pnp2542.deg_cL
#print axioms Found.Pnp2542.deg_cK
#print axioms Found.Pnp2542.deg_gF
#print axioms Found.Pnp2542.deg_gFs
#print axioms Found.Pnp2542.deg_topL
#print axioms Found.Pnp2542.sum_topL
#print axioms Found.Pnp2542.sum_gts
#print axioms Found.Pnp2542.inp_dep
#print axioms Found.Pnp2542.beq_eq
#print axioms Found.Pnp2542.beq_self
#print axioms Found.Pnp2542.beq_ne
#print axioms Found.Pnp2542.notin_of_mem
#print axioms Found.Pnp2542.len_rmK
#print axioms Found.Pnp2542.rm_ne
#print axioms Found.Pnp2542.notin_rm
#print axioms Found.Pnp2542.miss
#print axioms Found.Pnp2542.setv_ne
#print axioms Found.Pnp2542.cnt_cong
#print axioms Found.Pnp2542.gv_cong
#print axioms Found.Pnp2542.len_cks
#print axioms Found.Pnp2542.agree_set
#print axioms Found.Pnp2542.agree_ext
#print axioms Found.Pnp2542.ind_gate
#print axioms Found.Pnp2542.all_ind
#print axioms Found.Pnp2542.tb_mod6
