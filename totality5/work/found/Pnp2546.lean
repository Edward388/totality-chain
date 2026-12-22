/-
  T330 piece 2546. found/Pnp2546 -- W37 attack (pp), step 5d: bottom gates that are arbitrary juntas.
  Walls avoided: W53 (Pnp2524) for bottom gates of any kind that read at most d input bits; Tardos-Barrington 1998
  (original checked). A junta gate (K, h) outputs h (x restricted to the index list K). Its exact F_3 representation
  jrep K h (sum over the two values of each read bit of the literal indicator times the rest) has degree at most |K|
  (deg_jrep) and value emb (h (x|K)) (jrep_ok). So the mod-3 part of the count of true junta gates has an F_3
  representation of degree d, and the gates miss a block as in Pnp2542 (ind_junta). Pnp2544.tb_any then gives:
  a top gate A (N mod 2, N mod 3) on N = k0 + #{true junta gates of fan-in <= d} computes neither AND_n (tb_junta)
  nor NOR_n (tb_junta_nor) once (d + d) 2^(d+1) < s and (d + 1) s <= n. Integer weights on the top are repeated gates,
  and gates made constant by a restriction go into k0. This is the bridge asked by window 4 for lib/acc/AccKillT.
    * rdK, jrep, cz_cond, VK, jrep_ok, deg_jrep, JG, jv, jts, jreps, VJ, FanJ, sum_jreps, topJ, sum_topJ, deg_jreps,
      deg_topJ, AgreeK, rdK_cong, agreeK_set, agreeK_ext, cksK, len_cksK, ind_junta, all_indJ, tb_junta, negJ,
      agK, mapNot, rdK_neg, map_not2, sumH_neg, sumH_congJ, fanJ_neg, vJ_neg, tb_junta_nor.
  CIC dependence: none.
-/
import found.Pnp2544
namespace Found.Pnp2546
set_option autoImplicit false
open Found.Pnp2466
open Found.Pnp2466.Z3
open Found.Pnp2467 (prodL)
open Found.Pnp2468 (andB ind emb)
open Found.Pnp2469 (E sumF sumF_app sumF_prod chiE)
open Found.Pnp2492 (S3)
open Found.Pnp2496 (par m3)
open Found.Pnp2497 (cz cz_add litC emb_lv z_one)
open Found.Pnp2528 (cnt_ind)
open Found.Pnp2530 (sumH AllInd Ext Indep setv)
open Found.Pnp2532 (DegL deg_mono deg_app deg_prod)
open Found.Pnp2536 (inp)
open Found.Pnp2540 (comp sum_comp)
open Found.Pnp2542 (cE ck inp_dep NotIn miss setv_ne)

def rdK (x : Nat -> Bool) : List Nat -> List Bool
  | [] => []
  | j :: K => x j :: rdK x K

/-- Exact F_3 representation of the junta r |-> h r on the index list K. -/
def jrep : List Nat -> (List Bool -> Bool) -> List (Prod Z3 (Nat -> Bool))
  | [], h => cond (h []) [(a1, E)] []
  | j :: K, h => prodL (litC (true, j)) (jrep K (fun r => h (true :: r))) ++
      prodL (litC (false, j)) (jrep K (fun r => h (false :: r)))

theorem cz_cond (b : Bool) (N : Nat) : cz (cond b (N + 1) N) = zadd (emb b) (cz N) := by
  cases b with
  | true => show zadd (cz N) a1 = zadd a1 (cz N); generalize cz N = c; cases c <;> rfl
  | false => show cz N = zadd a0 (cz N); generalize cz N = c; cases c <;> rfl

def VK (n : Nat) : List Nat -> Prop
  | [] => True
  | j :: K => j < n /\ VK n K

theorem jrep_ok (n : Nat) (x : Nat -> Bool) : forall (K : List Nat) (h : List Bool -> Bool), VK n K ->
    sumF n (jrep K h) x = emb (h (rdK x K))
  | [], h, _ => by
    show sumF n (cond (h []) [(a1, E)] []) x = emb (h [])
    cases h [] with
    | true => show zadd (zmul a1 (Found.Pnp2468.chiF n E x)) a0 = a1; rw [chiE]; rfl
    | false => rfl
  | j :: K, h, hv => by
    show sumF n (prodL (litC (true, j)) (jrep K (fun r => h (true :: r))) ++
      prodL (litC (false, j)) (jrep K (fun r => h (false :: r)))) x = emb (h (x j :: rdK x K))
    rw [sumF_app, sumF_prod, sumF_prod, emb_lv n x (true, j) hv.1, emb_lv n x (false, j) hv.1,
      jrep_ok n x K _ hv.2, jrep_ok n x K _ hv.2]
    show zadd (zmul (emb (x j)) (emb (h (true :: rdK x K)))) (zmul (emb (!(x j))) (emb (h (false :: rdK x K)))) =
      emb (h (x j :: rdK x K))
    cases x j with
    | true =>
      show zadd (zmul a1 (emb (h (true :: rdK x K)))) (zmul a0 (emb (h (false :: rdK x K)))) = emb (h (true :: rdK x K))
      generalize emb (h (true :: rdK x K)) = p; generalize emb (h (false :: rdK x K)) = q
      cases p <;> cases q <;> rfl
    | false =>
      show zadd (zmul a0 (emb (h (true :: rdK x K)))) (zmul a1 (emb (h (false :: rdK x K)))) = emb (h (false :: rdK x K))
      generalize emb (h (true :: rdK x K)) = p; generalize emb (h (false :: rdK x K)) = q
      cases p <;> cases q <;> rfl

theorem deg_jrep (n : Nat) : forall (K : List Nat) (h : List Bool -> Bool), DegL n K.length (jrep K h)
  | [], h => by
    show DegL n 0 (cond (h []) [(a1, E)] [])
    cases h [] with
    | true => exact ⟨cE n 0, trivial⟩
    | false => trivial
  | j :: K, h => by
    have e : 1 + K.length <= (j :: K).length := Nat.le_of_eq (Nat.add_comm 1 K.length)
    have hl : DegL n 1 (litC (true, j)) := ⟨cE n 1, cnt_ind n j, trivial⟩
    have hl' : DegL n 1 (litC (false, j)) := ⟨cE n 1, cnt_ind n j, trivial⟩
    exact deg_app n _ _ _ (deg_mono n e _ (deg_prod n 1 K.length _ _ hl (deg_jrep n K _)))
      (deg_mono n e _ (deg_prod n 1 K.length _ _ hl' (deg_jrep n K _)))

/-- A junta gate: the index list it reads and its truth table. -/
abbrev JG := Prod (List Nat) (List Bool -> Bool)

def jv (g : JG) (x : Nat -> Bool) : Bool := g.2 (rdK x g.1)

def jts : List JG -> List ((Nat -> Bool) -> Bool)
  | [] => []
  | g :: G => jv g :: jts G

def jreps : List JG -> List (Prod Z3 (Nat -> Bool))
  | [] => []
  | g :: G => jrep g.1 g.2 ++ jreps G

def VJ (n : Nat) : List JG -> Prop
  | [] => True
  | g :: G => VK n g.1 /\ VJ n G

def FanJ (d : Nat) : List JG -> Prop
  | [] => True
  | g :: G => g.1.length <= d /\ FanJ d G

theorem sum_jreps (n : Nat) (x : Nat -> Bool) : forall G : List JG, VJ n G ->
    sumF n (jreps G) x = cz (sumH x (jts G))
  | [], _ => rfl
  | g :: G, hv => by
    show sumF n (jrep g.1 g.2 ++ jreps G) x = cz (cond (jv g x) (sumH x (jts G) + 1) (sumH x (jts G)))
    rw [sumF_app, jrep_ok n x g.1 g.2 hv.1, sum_jreps n x G hv.2, cz_cond]; rfl

def topJ (G : List JG) (k0 : Nat) : List (Prod Z3 (Nat -> Bool)) := (cz k0, E) :: jreps G

theorem sum_topJ (n : Nat) (x : Nat -> Bool) (G : List JG) (k0 : Nat) (hv : VJ n G) :
    sumF n (topJ G k0) x = cz (k0 + sumH x (jts G)) := by
  show zadd (zmul (cz k0) (Found.Pnp2468.chiF n E x)) (sumF n (jreps G) x) = _
  rw [chiE, z_one, sum_jreps n x G hv, cz_add]

theorem deg_jreps (n d : Nat) : forall G : List JG, FanJ d G -> DegL n d (jreps G)
  | [], _ => trivial
  | g :: G, h => deg_app n d _ _ (deg_mono n h.1 _ (deg_jrep n g.1 g.2)) (deg_jreps n d G h.2)

theorem deg_topJ (n d : Nat) (G : List JG) (k0 : Nat) (h : FanJ d G) : DegL n d (topJ G k0) :=
  ⟨cE n d, deg_jreps n d G h⟩

def AgreeK (x x' : Nat -> Bool) : List Nat -> Prop
  | [] => True
  | j :: K => x j = x' j /\ AgreeK x x' K

theorem rdK_cong (x x' : Nat -> Bool) : forall K : List Nat, AgreeK x x' K -> rdK x K = rdK x' K
  | [], _ => rfl
  | j :: K, h => by
    show x j :: rdK x K = x' j :: rdK x' K
    rw [h.1, rdK_cong x x' K h.2]

theorem agK (x x' : Nat -> Bool) (hx : forall i, x i = x' i) : forall K : List Nat, AgreeK x x' K
  | [] => trivial
  | j :: K => ⟨hx j, agK x x' hx K⟩

def cksK (s : Nat) (ys : List (Nat -> Bool)) : List Nat -> List Nat
  | [] => []
  | j :: K => ck s 0 ys j :: cksK s ys K

theorem len_cksK (s : Nat) (ys : List (Nat -> Bool)) : forall K : List Nat, (cksK s ys K).length = K.length
  | [] => rfl
  | _ :: K => congrArg Nat.succ (len_cksK s ys K)

theorem agreeK_set (s : Nat) (ys : List (Nat -> Bool)) (i : Nat) (b : Bool) (e : Nat -> Bool) :
    forall K : List Nat, NotIn i (cksK s ys K) -> AgreeK (inp s ys (setv i b e)) (inp s ys e) K
  | [], _ => trivial
  | j :: K, h => ⟨inp_dep s ys 0 j _ _ (setv_ne i b e _ h.1), agreeK_set s ys i b e K h.2⟩

theorem agreeK_ext (s : Nat) (ys : List (Nat -> Bool)) (y z : Nat -> Bool) (hyz : forall j, y j = z j) :
    forall K : List Nat, AgreeK (inp s ys y) (inp s ys z) K
  | [] => trivial
  | j :: K => ⟨inp_dep s ys 0 j _ _ (hyz _), agreeK_ext s ys y z hyz K⟩

theorem ind_junta (s d : Nat) (ys : List (Nat -> Bool)) (g : JG) (hg : g.1.length <= d) :
    Ext (fun e => jv g (inp s ys e)) /\ Exists fun i => i < d + 1 /\ Indep i (fun e => jv g (inp s ys e)) := by
  refine ⟨fun y z h => congrArg g.2 (rdK_cong _ _ g.1 (agreeK_ext s ys y z h g.1)), ?_⟩
  have ⟨i, hi, hn⟩ := miss (d + 1) (cksK s ys g.1) (by rw [len_cksK]; exact Nat.lt_succ_of_le hg)
  exact ⟨i, hi, fun e b => congrArg g.2 (rdK_cong _ _ g.1 (agreeK_set s ys i b e g.1 hn))⟩

theorem all_indJ (s d : Nat) (ys : List (Nat -> Bool)) : forall G : List JG, FanJ d G ->
    AllInd (d + 1) (comp s ys (jts G))
  | [], _ => trivial
  | g :: G, h => ⟨ind_junta s d ys g h.1, all_indJ s d ys G h.2⟩

/-- **No top set over junta gates of fan-in d computes AND_n** once (d + d) 2^(d+1) < s and (d + 1) s <= n. -/
theorem tb_junta (n d s k0 : Nat) (G : List JG) (A : Bool -> S3 -> Bool) (hf : FanJ d G) (hv : VJ n G)
    (hs : (d + d) * 2 ^ (d + 1) < s) (hn : (d + 1) * s <= n)
    (h : forall x : Nat -> Bool, A (par (k0 + sumH x (jts G))) (m3 (k0 + sumH x (jts G))) = andB n x) : False :=
  Found.Pnp2544.tb_any n s d (d + 1) (topJ G k0) (deg_topJ n d G k0 hf) hs (Nat.succ_le_succ (Nat.zero_le d)) hn k0
    (jts G) A (fun x => sum_topJ n x G k0 hv) (fun ys _ => all_indJ s d ys G hf) h

def mapNot : List Bool -> List Bool
  | [] => []
  | b :: r => (!b) :: mapNot r

def negJ : List JG -> List JG
  | [] => []
  | g :: G => (g.1, fun r => g.2 (mapNot r)) :: negJ G

theorem rdK_neg (x : Nat -> Bool) : forall K : List Nat, rdK (fun i => !(x i)) K = mapNot (rdK x K)
  | [] => rfl
  | j :: K => congrArg (List.cons (!(x j))) (rdK_neg x K)

theorem map_not2 : forall r : List Bool, mapNot (mapNot r) = r
  | [] => rfl
  | b :: r => by
    show (!(!b)) :: mapNot (mapNot r) = b :: r
    rw [map_not2 r]; cases b <;> rfl

theorem sumH_neg (x : Nat -> Bool) : forall G : List JG,
    sumH (fun i => !(x i)) (jts (negJ G)) = sumH x (jts G)
  | [] => rfl
  | g :: G => by
    show cond (g.2 (mapNot (rdK (fun i => !(x i)) g.1))) (sumH (fun i => !(x i)) (jts (negJ G)) + 1)
        (sumH (fun i => !(x i)) (jts (negJ G))) = cond (g.2 (rdK x g.1)) (sumH x (jts G) + 1) (sumH x (jts G))
    rw [rdK_neg, map_not2, sumH_neg x G]

theorem sumH_congJ (x x' : Nat -> Bool) (hx : forall i, x i = x' i) : forall G : List JG,
    sumH x (jts G) = sumH x' (jts G)
  | [] => rfl
  | g :: G => by
    show cond (g.2 (rdK x g.1)) (sumH x (jts G) + 1) (sumH x (jts G)) =
      cond (g.2 (rdK x' g.1)) (sumH x' (jts G) + 1) (sumH x' (jts G))
    rw [rdK_cong x x' g.1 (agK x x' hx g.1), sumH_congJ x x' hx G]

theorem fanJ_neg (d : Nat) : forall G : List JG, FanJ d G -> FanJ d (negJ G)
  | [], _ => trivial
  | _ :: G, h => ⟨h.1, fanJ_neg d G h.2⟩

theorem vJ_neg (n : Nat) : forall G : List JG, VJ n G -> VJ n (negJ G)
  | [], _ => trivial
  | _ :: G, h => ⟨h.1, vJ_neg n G h.2⟩

/-- **The same for NOR_n** (AND of the negated inputs). -/
theorem tb_junta_nor (n d s k0 : Nat) (G : List JG) (A : Bool -> S3 -> Bool) (hf : FanJ d G) (hv : VJ n G)
    (hs : (d + d) * 2 ^ (d + 1) < s) (hn : (d + 1) * s <= n)
    (h : forall x : Nat -> Bool, A (par (k0 + sumH x (jts G))) (m3 (k0 + sumH x (jts G))) =
      andB n (fun i => !(x i))) : False :=
  tb_junta n d s k0 (negJ G) A (fanJ_neg d G hf) (vJ_neg n G hv) hs hn (fun x => by
    have t := h (fun i => !(x i))
    have nn : forall i, (!(!(x i))) = x i := fun i => by cases x i <;> rfl
    rw [Found.Pnp2532.and_ext n _ x (fun j _ => nn j), ← sumH_neg (fun i => !(x i)) G,
      sumH_congJ (fun i => !(!(x i))) x nn (negJ G)] at t
    exact t)

end Found.Pnp2546

#print axioms Found.Pnp2546.cz_cond
#print axioms Found.Pnp2546.jrep_ok
#print axioms Found.Pnp2546.deg_jrep
#print axioms Found.Pnp2546.sum_jreps
#print axioms Found.Pnp2546.sum_topJ
#print axioms Found.Pnp2546.deg_jreps
#print axioms Found.Pnp2546.deg_topJ
#print axioms Found.Pnp2546.rdK_cong
#print axioms Found.Pnp2546.agK
#print axioms Found.Pnp2546.len_cksK
#print axioms Found.Pnp2546.agreeK_set
#print axioms Found.Pnp2546.agreeK_ext
#print axioms Found.Pnp2546.ind_junta
#print axioms Found.Pnp2546.all_indJ
#print axioms Found.Pnp2546.tb_junta
#print axioms Found.Pnp2546.rdK_neg
#print axioms Found.Pnp2546.map_not2
#print axioms Found.Pnp2546.sumH_neg
#print axioms Found.Pnp2546.sumH_congJ
#print axioms Found.Pnp2546.fanJ_neg
#print axioms Found.Pnp2546.vJ_neg
#print axioms Found.Pnp2546.tb_junta_nor
