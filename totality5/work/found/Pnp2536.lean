/-
  T330 piece 2536. found/Pnp2536 -- W37 attack (pp), step 4c: one more block (Tardos-Barrington Lemma 3, one step).
  Walls avoided: as Pnp2526 (W53; Tardos-Barrington 1998 Lemma 3, original checked). Blocks are kept as vectors
  ys = y_0 .. y_{j-1} on chunks of s variables (Pnp2534); on block vector eps, chunk i takes the value
  y_i(r) || eps_i at its relative index r, so the variables with y_i(r) = false form block i and follow eps_i, and
  all other variables are true (inp). The invariant Inv says that P takes one value c on every such input.
  Step (step): if Inv holds for ys with |ys| = j, P has degree at most d and (d + d) 2^j < s, then some y with
  y != 1^s (a nonempty block) keeps Inv for ys ++ [y]. For each of the 2^j vectors e (allE), the sum
  Q_e = P(chunks of e, then y) - c is a character sum in the s chunk variables (Pnp2534.chunk_sum) of degree <= d
  vanishing at y = 1^s; Pnp2532.common_zero gives a common zero y != 1^s. For a new eps, eps_j = true gives the old
  input, eps_j = false gives the chunk y with the old blocks at the e that agrees with eps (cv_ext, all_cover).
    * cv, inp, Inv, xin_true, cv_snoc, cv_ext, allE, AllE, allE_app, allE_map, all_cover, len_app', len_map',
      len_allE, qOf, qsOf, z_cancel, sum_q, deg_q, one_q, allL_qs, len_qs, allZ_qs, inv_nil, step.
  CIC dependence: none.
-/
import found.Pnp2534
import lib.Semi
namespace Found.Pnp2536
set_option autoImplicit false
open Found.Pnp2466
open Found.Pnp2466.Z3
open Found.Pnp2468 (cons shx)
open Found.Pnp2469 (E sumF chiE)
open Found.Pnp2519 (ltB)
open Found.Pnp2528 (subL)
open Found.Pnp2532 (DegL AllL allZ zz deg_mono common_zero sumF_ext)
open Found.Pnp2534 (xinC sigC chunk_sum deg_sub)

/-- The chunk values of the blocks ys on block vector eps (absolute variable index). -/
def cv (s : Nat) : Nat -> List (Nat -> Bool) -> (Nat -> Bool) -> List (Nat -> Bool)
  | _, [], _ => []
  | o, y :: ys, eps => (fun v => y (v - o) || eps 0) :: cv s (o + s) ys (shx eps)

/-- The input: block i follows eps_i, everything else true. -/
def inp (s : Nat) (ys : List (Nat -> Bool)) (eps : Nat -> Bool) : Nat -> Bool := xinC s 0 (cv s 0 ys eps) (fun _ => true)

def Inv (n s : Nat) (P : List (Prod Z3 (Nat -> Bool))) (c : Z3) (ys : List (Nat -> Bool)) : Prop :=
  forall eps : Nat -> Bool, sumF n P (inp s ys eps) = c

theorem xin_true (s o v : Nat) : xinC s o [] (fun _ => true) v = true := by
  show cond (ltB v (o + s)) true true = true
  cases ltB v (o + s) <;> rfl

theorem cv_snoc (s : Nat) (y : Nat -> Bool) (v : Nat) : forall (ys : List (Nat -> Bool)) (o : Nat) (eps : Nat -> Bool),
    xinC s o (cv s o (ys ++ [y]) eps) (fun _ => true) v = xinC s o (cv s o ys eps) (fun r => y r || eps ys.length) v
  | [], o, eps => by
    show cond (ltB v (o + s)) (y (v - o) || eps 0) (xinC s (o + s) [] (fun _ => true) v) =
      cond (ltB v (o + s)) (y (v - o) || eps 0) true
    rw [xin_true]
  | y0 :: ys, o, eps => by
    show cond (ltB v (o + s)) (y0 (v - o) || eps 0) (xinC s (o + s) (cv s (o + s) (ys ++ [y]) (shx eps)) (fun _ => true) v) =
      cond (ltB v (o + s)) (y0 (v - o) || eps 0) (xinC s (o + s) (cv s (o + s) ys (shx eps)) (fun r => y r || eps (ys.length + 1)) v)
    rw [cv_snoc s y v ys (o + s) (shx eps)]
    rfl

theorem cv_ext (s : Nat) (y : Nat -> Bool) (v : Nat) : forall (ys : List (Nat -> Bool)) (o : Nat) (e eps : Nat -> Bool),
    (forall i, i < ys.length -> e i = eps i) -> xinC s o (cv s o ys e) y v = xinC s o (cv s o ys eps) y v
  | [], _, _, _, _ => rfl
  | y0 :: ys, o, e, eps, h => by
    show cond (ltB v (o + s)) (y0 (v - o) || e 0) (xinC s (o + s) (cv s (o + s) ys (shx e)) y v) =
      cond (ltB v (o + s)) (y0 (v - o) || eps 0) (xinC s (o + s) (cv s (o + s) ys (shx eps)) y v)
    rw [h 0 (Nat.zero_lt_succ _), cv_ext s y v ys (o + s) (shx e) (shx eps) (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))]

/-- All block vectors of length j. -/
def allE : Nat -> List (Nat -> Bool)
  | 0 => [fun _ => true]
  | j + 1 => LibAccMcsp.mapB (cons false) (allE j) ++ LibAccMcsp.mapB (cons true) (allE j)

def AllE (Q : (Nat -> Bool) -> Prop) : List (Nat -> Bool) -> Prop
  | [] => True
  | e :: L => Q e /\ AllE Q L

theorem allE_app (Q : (Nat -> Bool) -> Prop) : forall A B : List (Nat -> Bool), AllE Q (A ++ B) -> AllE Q A /\ AllE Q B
  | [], _, h => ⟨trivial, h⟩
  | _ :: A, B, h => ⟨⟨h.1, (allE_app Q A B h.2).1⟩, (allE_app Q A B h.2).2⟩

theorem allE_map (Q : (Nat -> Bool) -> Prop) (f : (Nat -> Bool) -> Nat -> Bool) : forall L : List (Nat -> Bool),
    AllE Q (LibAccMcsp.mapB f L) -> AllE (fun e => Q (f e)) L
  | [], _ => trivial
  | _ :: L, h => ⟨h.1, allE_map Q f L h.2⟩

/-- **Every block vector is matched below j by a member of allE j.** -/
theorem all_cover : forall (j : Nat) (Q : (Nat -> Bool) -> Prop), AllE Q (allE j) -> forall eps : Nat -> Bool,
    Exists fun e => Q e /\ forall i, i < j -> e i = eps i
  | 0, _, h, _ => ⟨_, h.1, fun _ hi => absurd hi (Nat.not_succ_le_zero _)⟩
  | j + 1, Q, h, eps => by
    have hs := allE_app Q _ _ h
    have hb : AllE (fun e => Q (cons (eps 0) e)) (allE j) := by
      cases e0 : eps 0 with
      | false => exact allE_map Q _ _ hs.1
      | true => exact allE_map Q _ _ hs.2
    have ⟨e, he, ha⟩ := all_cover j _ hb (shx eps)
    exact ⟨cons (eps 0) e, he, fun i hi => by
      cases i with
      | zero => rfl
      | succ i => exact ha i (Nat.lt_of_succ_lt_succ hi)⟩

theorem len_app' {A : Type} : forall a b : List A, (a ++ b).length = a.length + b.length
  | [], b => (Nat.zero_add _).symm
  | _ :: a, b => by
    show (a ++ b).length + 1 = a.length + 1 + b.length
    rw [len_app' a b, Nat.succ_add]

theorem len_map' {A B : Type} (f : A -> B) : forall a : List A, (LibAccMcsp.mapB f a).length = a.length
  | [] => rfl
  | _ :: a => congrArg Nat.succ (len_map' f a)

theorem len_allE : forall j : Nat, (allE j).length = 2 ^ j
  | 0 => rfl
  | j + 1 => by
    show (LibAccMcsp.mapB (cons false) (allE j) ++ LibAccMcsp.mapB (cons true) (allE j)).length = 2 ^ (j + 1)
    rw [len_app', len_map', len_map', len_allE j, Nat.pow_succ, Nat.mul_two]

/-- Q_e = P(chunks of e, current chunk y) - c, in the s chunk variables. -/
def qOf (n s : Nat) (P : List (Prod Z3 (Nat -> Bool))) (c : Z3) (ys : List (Nat -> Bool)) (e : Nat -> Bool) :
    List (Prod Z3 (Nat -> Bool)) := (zmul a2 c, E) :: subL n (sigC s 0 (cv s 0 ys e)) P

def qsOf (n s : Nat) (P : List (Prod Z3 (Nat -> Bool))) (c : Z3) (ys : List (Nat -> Bool)) :
    List (Nat -> Bool) -> List (List (Prod Z3 (Nat -> Bool)))
  | [] => []
  | e :: L => qOf n s P c ys e :: qsOf n s P c ys L

theorem z_cancel : forall c q : Z3, (zz (zadd (zmul a2 c) q) = true <-> q = c) := by
  intro c q
  cases c <;> cases q <;> exact ⟨fun h => by first | rfl | exact Bool.noConfusion h, fun h => by first | rfl | exact Z3.noConfusion h⟩

theorem sum_q (n s : Nat) (P : List (Prod Z3 (Nat -> Bool))) (c : Z3) (ys : List (Nat -> Bool)) (e y : Nat -> Bool) :
    sumF s (qOf n s P c ys e) y = zadd (zmul a2 c) (sumF n P (xinC s 0 (cv s 0 ys e) y)) := by
  show zadd (zmul (zmul a2 c) (Found.Pnp2468.chiF s E y)) (sumF s (subL n (sigC s 0 (cv s 0 ys e)) P) y) = _
  rw [chiE, chunk_sum]
  generalize sumF s (subL n (sigC s 0 (cv s 0 ys e)) P) y = q
  cases c <;> rfl

theorem deg_q (n s d : Nat) (P : List (Prod Z3 (Nat -> Bool))) (c : Z3) (ys : List (Nat -> Bool)) (e : Nat -> Bool)
    (hP : DegL n d P) : DegL s d (qOf n s P c ys e) :=
  ⟨by show Found.Pnp2528.cnt s (fun _ => false) <= d; rw [Found.Pnp2528.cnt_nil]; exact Nat.zero_le _,
   deg_sub n s d _ P hP⟩

theorem one_q (n s : Nat) (P : List (Prod Z3 (Nat -> Bool))) (c : Z3) (ys : List (Nat -> Bool)) (e : Nat -> Bool)
    (hI : Inv n s P c ys) : sumF s (qOf n s P c ys e) (fun _ => true) = a0 := by
  rw [sum_q]
  have t : sumF n P (xinC s 0 (cv s 0 ys e) (fun _ => true)) = c := hI e
  rw [t]; cases c <;> rfl

theorem allL_qs (n s : Nat) (P : List (Prod Z3 (Nat -> Bool))) (c : Z3) (ys : List (Nat -> Bool))
    (R : List (Prod Z3 (Nat -> Bool)) -> Prop) (h : forall e, R (qOf n s P c ys e)) :
    forall L : List (Nat -> Bool), AllL R (qsOf n s P c ys L)
  | [] => trivial
  | e :: L => ⟨h e, allL_qs n s P c ys R h L⟩

theorem len_qs (n s : Nat) (P : List (Prod Z3 (Nat -> Bool))) (c : Z3) (ys : List (Nat -> Bool)) :
    forall L : List (Nat -> Bool), (qsOf n s P c ys L).length = L.length
  | [] => rfl
  | _ :: L => congrArg Nat.succ (len_qs n s P c ys L)

theorem allZ_qs (n s : Nat) (P : List (Prod Z3 (Nat -> Bool))) (c : Z3) (ys : List (Nat -> Bool)) (y : Nat -> Bool) :
    forall L : List (Nat -> Bool), allZ s y (qsOf n s P c ys L) = true ->
      AllE (fun e => sumF n P (xinC s 0 (cv s 0 ys e) y) = c) L
  | [], _ => trivial
  | e :: L, h => by
    have hb := Found.Pnp2532.band_t _ _ h
    refine ⟨?_, allZ_qs n s P c ys y L hb.2⟩
    have q := hb.1
    rw [sum_q] at q
    exact (z_cancel _ _).1 q

theorem inv_nil (n s : Nat) (P : List (Prod Z3 (Nat -> Bool))) :
    Inv n s P (sumF n P (fun _ => true)) [] := fun _ =>
  sumF_ext n _ _ (fun v _ => xin_true s 0 v) P

/-- **One more block (Tardos-Barrington Lemma 3, one step).** -/
theorem step (n s d : Nat) (P : List (Prod Z3 (Nat -> Bool))) (c : Z3) (ys : List (Nat -> Bool))
    (hP : DegL n d P) (hI : Inv n s P c ys) (hs : (d + d) * 2 ^ ys.length < s) :
    Exists fun y : Nat -> Bool => Found.Pnp2468.andB s y = false /\ Inv n s P c (ys ++ [y]) := by
  have hl : (d + d) * (qsOf n s P c ys (allE ys.length)).length < s := by
    rw [len_qs, len_allE]; exact hs
  have ⟨y, hy, hz⟩ := common_zero s d _ (allL_qs n s P c ys _ (fun e => deg_q n s d P c ys e hP) _)
    (allL_qs n s P c ys _ (fun e => one_q n s P c ys e hI) _) hl
  refine ⟨y, hy, fun eps => ?_⟩
  have ex : forall v, inp s (ys ++ [y]) eps v = xinC s 0 (cv s 0 ys eps) (fun r => y r || eps ys.length) v :=
    fun v => cv_snoc s y v ys 0 eps
  rw [sumF_ext n _ _ (fun v _ => ex v) P]
  cases ej : eps ys.length with
  | true =>
    have et : forall v, xinC s 0 (cv s 0 ys eps) (fun r => y r || true) v = inp s ys eps v := by
      intro v
      show xinC s 0 (cv s 0 ys eps) (fun r => y r || true) v = xinC s 0 (cv s 0 ys eps) (fun _ => true) v
      have g : forall (cs : List (Nat -> Bool)) (o : Nat),
          xinC s o cs (fun r => y r || true) v = xinC s o cs (fun _ => true) v := by
        intro cs
        induction cs with
        | nil => intro o; show cond (ltB v (o + s)) (y (v - o) || true) true = cond (ltB v (o + s)) true true
                 cases y (v - o) <;> rfl
        | cons c cs ih => intro o; show cond (ltB v (o + s)) (c v) (xinC s (o + s) cs _ v) = cond (ltB v (o + s)) (c v) (xinC s (o + s) cs _ v)
                          rw [ih (o + s)]
      exact g _ 0
    rw [sumF_ext n _ _ (fun v _ => et v) P]
    exact hI eps
  | false =>
    have ef : forall v, xinC s 0 (cv s 0 ys eps) (fun r => y r || false) v = xinC s 0 (cv s 0 ys eps) y v := by
      intro v
      have g : forall (cs : List (Nat -> Bool)) (o : Nat),
          xinC s o cs (fun r => y r || false) v = xinC s o cs y v := by
        intro cs
        induction cs with
        | nil => intro o; show cond (ltB v (o + s)) (y (v - o) || false) true = cond (ltB v (o + s)) (y (v - o)) true
                 cases y (v - o) <;> rfl
        | cons c cs ih => intro o; show cond (ltB v (o + s)) (c v) (xinC s (o + s) cs _ v) = cond (ltB v (o + s)) (c v) (xinC s (o + s) cs _ v)
                          rw [ih (o + s)]
      exact g _ 0
    rw [sumF_ext n _ _ (fun v _ => ef v) P]
    have ⟨e, he, ha⟩ := all_cover ys.length _ (allZ_qs n s P c ys y _ hz) eps
    rw [← sumF_ext n _ _ (fun v _ => cv_ext s y v ys 0 e eps ha) P]
    exact he

end Found.Pnp2536

#print axioms Found.Pnp2536.xin_true
#print axioms Found.Pnp2536.cv_snoc
#print axioms Found.Pnp2536.cv_ext
#print axioms Found.Pnp2536.allE_app
#print axioms Found.Pnp2536.allE_map
#print axioms Found.Pnp2536.all_cover
#print axioms Found.Pnp2536.len_app'
#print axioms Found.Pnp2536.len_map'
#print axioms Found.Pnp2536.len_allE
#print axioms Found.Pnp2536.z_cancel
#print axioms Found.Pnp2536.sum_q
#print axioms Found.Pnp2536.deg_q
#print axioms Found.Pnp2536.one_q
#print axioms Found.Pnp2536.allL_qs
#print axioms Found.Pnp2536.len_qs
#print axioms Found.Pnp2536.allZ_qs
#print axioms Found.Pnp2536.inv_nil
#print axioms Found.Pnp2536.step
