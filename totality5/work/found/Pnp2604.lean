/-
  T330 piece 2604. found/Pnp2604 -- W53 correction, piece R3b: a monomial in negated inputs as an F_3 combination of
  MOD_2 gates.
  For the MOD_3 half of the IKK construction (arXiv:2106.02947, Prop. 3.1; original checked) each monomial AND_S y
  must be a mod-3 count of MOD_2 gates. Derived here: over F_3, with p_T the parity of y over T,
  AND_S y = sum over T subset of S of (-1)^{|S| + |T|} p_T (and_par; from the recurrence G (i :: S) = 2 G S - [S = []]
  for G S = sum_T (-1)^{|T|} p_T). In the gate model the parity of the negated inputs over T is one MOD_2 gate pg T
  (gval_pg), so the gate list hL S (pg T once or twice by the sign) has count mod 3 equal to AND over S of the negated
  inputs (cnt_hL); it has at most 2^{|S|+1} gates, each of period 2 in its value.
    * subsL, sumL, sumL_app, sumL_map, sumL_congr, sumL_neg, sumL_add, parY, Gs, Es, sg_neg, sg_z, sg_sum, es_cons,
      bit_not, gs_cons, neg_neg', and_par, desc_tail, allLt_tail, subs_props, lsum_add, lsum_zero, lsum_single,
      lsum_restrD, ev_one_add, ev_sS, pg, gval_pg, mult, hL, cnt_app, cnt_mult, cnt_hLs, cnt_hL, len_subsL, len_hL, per_pg.
  CIC dependence: none.
-/
import found.Pnp2602
import found.Pnp2590
namespace Found.Pnp2604
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2587 (F3 add mul neg bit add_assoc add_comm neg_add)
open Found.Pnp2588 (ofN ofN_add)
open Found.Pnp2589 (cnt ofN_c1)
open Found.Pnp2579 (Gate gval)
open Found.Pnp2578 (lsum)
open Found.Pnp2595 (ev andL)
open Found.Pnp2597 (Desc AllLt sS allLt_mono allLt_desc)
open Found.Pnp2599 (memB restr allLt_memB)
open Found.Pnp2602 (sg sg_succ sg_add ev_succ)

def subsL : List Nat -> List (List Nat)
  | [] => [[]]
  | i :: S => subsL S ++ (subsL S).map (fun T => i :: T)

def sumL (f : List Nat -> F3) : List (List Nat) -> F3
  | [] => F3.z
  | T :: l => add (f T) (sumL f l)

theorem sumL_app (f : List Nat -> F3) : forall l1 l2 : List (List Nat), sumL f (l1 ++ l2) = add (sumL f l1) (sumL f l2)
  | [], _ => rfl
  | T :: l1, l2 => by
    show add (f T) (sumL f (l1 ++ l2)) = add (add (f T) (sumL f l1)) (sumL f l2)
    rw [sumL_app f l1 l2, add_assoc]

theorem sumL_map (f : List Nat -> F3) (g : List Nat -> List Nat) : forall l : List (List Nat),
    sumL f (l.map g) = sumL (fun T => f (g T)) l
  | [] => rfl
  | T :: l => by show add (f (g T)) (sumL f (l.map g)) = _; rw [sumL_map f g l]; rfl

theorem sumL_congr (f g : List Nat -> F3) (h : forall T, f T = g T) : forall l : List (List Nat), sumL f l = sumL g l
  | [] => rfl
  | T :: l => by show add (f T) (sumL f l) = add (g T) (sumL g l); rw [h T, sumL_congr f g h l]

theorem sumL_neg (f : List Nat -> F3) : forall l : List (List Nat), sumL (fun T => neg (f T)) l = neg (sumL f l)
  | [] => rfl
  | T :: l => by show add (neg (f T)) (sumL _ l) = neg (add (f T) (sumL f l)); rw [sumL_neg f l, neg_add]

theorem sumL_add (f g : List Nat -> F3) : forall l : List (List Nat), sumL (fun T => add (f T) (g T)) l = add (sumL f l) (sumL g l)
  | [] => rfl
  | T :: l => by
    show add (add (f T) (g T)) (sumL _ l) = add (add (f T) (sumL f l)) (add (g T) (sumL g l))
    rw [sumL_add f g l]
    generalize f T = a; generalize g T = b; generalize sumL f l = c; generalize sumL g l = d
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

def parY (y : Nat -> Bool) : List Nat -> Bool
  | [] => false
  | i :: T => xor (y i) (parY y T)

def Gs (y : Nat -> Bool) (S : List Nat) : F3 := sumL (fun T => sg T.length (bit (parY y T))) (subsL S)
def Es (S : List Nat) : F3 := sumL (fun T => sg T.length F3.o) (subsL S)

theorem sg_neg (m : Nat) (v : F3) : sg m (neg v) = neg (sg m v) := by
  show cond (ev m) _ _ = neg (cond (ev m) _ _); cases ev m <;> cases v <;> rfl

theorem sg_z (m : Nat) : sg m F3.z = F3.z := by show cond (ev m) _ _ = _; cases ev m <;> rfl

theorem sg_sum (a : Nat) (v : F3) : forall b, sg (a + b) v = sg a (sg b v)
  | 0 => by show sg a v = sg a (cond (ev 0) v (neg v)); rfl
  | b + 1 => by
    show sg (a + b + 1) v = sg a (sg (b + 1) v)
    rw [sg_succ, sg_succ, sg_sum a v b, sg_neg]

theorem es_cons (i : Nat) (S : List Nat) : Es (i :: S) = F3.z := by
  show sumL _ (subsL S ++ (subsL S).map (fun T => i :: T)) = F3.z
  rw [sumL_app, sumL_map]
  rw [sumL_congr (fun T => sg (i :: T).length F3.o) (fun T => neg (sg T.length F3.o)) (fun T => sg_succ _ _), sumL_neg]
  generalize sumL (fun T => sg T.length F3.o) (subsL S) = A
  cases A <;> rfl

theorem bit_not (p : Bool) : bit (!p) = add F3.o (neg (bit p)) := by cases p <;> rfl

theorem gs_cons (y : Nat -> Bool) (i : Nat) (S : List Nat) :
    Gs y (i :: S) = cond (y i) (add (Gs y S) (add (neg (Es S)) (Gs y S))) F3.z := by
  show sumL _ (subsL S ++ (subsL S).map (fun T => i :: T)) = _
  rw [sumL_app, sumL_map]
  rw [sumL_congr (fun T => sg (i :: T).length (bit (parY y (i :: T)))) (fun T => neg (sg T.length (bit (xor (y i) (parY y T)))))
    (fun T => sg_succ _ _), sumL_neg]
  show add (Gs y S) (neg (sumL (fun T => sg T.length (bit (xor (y i) (parY y T)))) (subsL S))) = _
  cases y i with
  | false =>
    rw [sumL_congr (fun T => sg T.length (bit (xor false (parY y T)))) (fun T => sg T.length (bit (parY y T))) (fun T => by cases parY y T <;> rfl)]
    show add (Gs y S) (neg (Gs y S)) = F3.z
    exact Found.Pnp2587.add_neg _
  | true =>
    rw [sumL_congr (fun T => sg T.length (bit (xor true (parY y T)))) (fun T => add (sg T.length F3.o) (neg (sg T.length (bit (parY y T)))))
      (fun T => by rw [show xor true (parY y T) = !(parY y T) by cases parY y T <;> rfl, bit_not, sg_add, sg_neg]), sumL_add, sumL_neg]
    show add (Gs y S) (neg (add (Es S) (neg (Gs y S)))) = add (Gs y S) (add (neg (Es S)) (Gs y S))
    generalize Gs y S = G; generalize Es S = E
    cases G <;> cases E <;> rfl

theorem neg_neg' (v : F3) : neg (neg v) = v := by cases v <;> rfl

/-- **Over F_3, AND over a nonempty S is the signed sum of the parities over subsets of S.** -/
theorem and_par (y : Nat -> Bool) : forall (i : Nat) (S : List Nat), sg (S.length + 1) (Gs y (i :: S)) = bit (andL y (i :: S))
  | i, [] => by
    rw [gs_cons]
    show sg 1 (cond (y i) (add (Gs y []) (add (neg (Es [])) (Gs y []))) F3.z) = bit (y i && true)
    cases y i <;> rfl
  | i, j :: S => by
    rw [gs_cons, es_cons]
    have ih := and_par y j S
    show sg (S.length + 1 + 1) (cond (y i) (add (Gs y (j :: S)) (add (neg F3.z) (Gs y (j :: S)))) F3.z) = bit (y i && andL y (j :: S))
    cases y i with
    | false => exact sg_z _
    | true =>
      show sg (S.length + 1 + 1) (add (Gs y (j :: S)) (add F3.z (Gs y (j :: S)))) = bit (andL y (j :: S))
      have e : add (Gs y (j :: S)) (add F3.z (Gs y (j :: S))) = neg (Gs y (j :: S)) := by
        generalize Gs y (j :: S) = G; cases G <;> rfl
      rw [e, sg_succ, sg_neg, neg_neg', <- ih]

theorem desc_tail (i : Nat) : forall S : List Nat, Desc (i :: S) -> Desc S
  | [], _ => trivial
  | _ :: _, h => h.2

theorem allLt_tail (m i : Nat) (S : List Nat) (h : AllLt m (i :: S)) : AllLt m S := h.2

/-- Subsets of a descending list are descending and below whatever bounds the list. -/
theorem subs_props : forall (S : List Nat), Desc S -> forall T, List.Mem T (subsL S) ->
    Desc T /\ forall m, AllLt m S -> AllLt m T
  | [], _, T, h => by
    cases h with
    | head => exact ⟨trivial, fun _ _ => trivial⟩
    | tail _ h2 => exact nomatch h2
  | i :: S, hd, T, h => by
    have hS := desc_tail i S hd
    have hA := allLt_desc i S hd
    cases Found.Pnp2592.mem_app_or (subsL S) _ h with
    | inl h1 =>
      obtain ⟨d1, a1⟩ := subs_props S hS T h1
      exact ⟨d1, fun m hm => a1 m hm.2⟩
    | inr h1 =>
      obtain ⟨T', hm, e⟩ := Found.Pnp2599.mem_map' (fun T => i :: T) T (subsL S) h1
      obtain ⟨d1, a1⟩ := subs_props S hS T' hm
      rw [e]
      refine ⟨?_, fun m hm2 => ⟨hm2.1, a1 m hm2.2⟩⟩
      cases T' with
      | nil => trivial
      | cons j T'' => exact ⟨(a1 i hA).1, d1⟩

theorem lsum_add (c1 c2 : Nat -> Nat) (x : Nat -> Bool) : forall n, lsum (fun j => c1 j + c2 j) x n = lsum c1 x n + lsum c2 x n
  | 0 => rfl
  | n + 1 => by
    show lsum (fun j => c1 j + c2 j) x n + cond (x n) (c1 n + c2 n) 0 = lsum c1 x n + cond (x n) (c1 n) 0 + (lsum c2 x n + cond (x n) (c2 n) 0)
    rw [lsum_add c1 c2 x n]
    cases x n with
    | false => show lsum c1 x n + lsum c2 x n + 0 = lsum c1 x n + 0 + (lsum c2 x n + 0); rfl
    | true => show _ + (c1 n + c2 n) = lsum c1 x n + c1 n + (lsum c2 x n + c2 n); lib_nat

theorem lsum_zero (c : Nat -> Nat) (x : Nat -> Bool) : forall n, (forall j, j < n -> c j = 0) -> lsum c x n = 0
  | 0, _ => rfl
  | n + 1, h => by
    show lsum c x n + cond (x n) (c n) 0 = 0
    rw [lsum_zero c x n (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]; cases x n <;> rfl

theorem lsum_single (i v : Nat) (x : Nat -> Bool) : forall n, i < n -> lsum (fun j => cond (Nat.beq j i) v 0) x n = cond (x i) v 0
  | 0, h => absurd h (Nat.not_lt_zero i)
  | n + 1, h => by
    show lsum (fun j => cond (Nat.beq j i) v 0) x n + cond (x n) (cond (Nat.beq n i) v 0) 0 = cond (x i) v 0
    cases Found.Pnp2581.lt_or_ge' i n with
    | inl l =>
      rw [lsum_single i v x n l, Found.Pnp2587.beq_ne' (fun e => Nat.lt_irrefl i (by rw [e] at l; exact l))]
      cases x n <;> rfl
    | inr g =>
      have e : i = n := Nat.le_antisymm (Nat.le_of_lt_succ h) g
      rw [lsum_zero _ x n (fun j hj => by
        show cond (Nat.beq j i) v 0 = 0
        rw [Found.Pnp2587.beq_ne' (fun e2 => Nat.lt_irrefl n (by rw [e2, e] at hj; exact hj))]; rfl), e,
        Found.Pnp2565.beq_self]
      cases x n <;> exact Nat.zero_add _

/-- **For a descending list below n, the gate-model sum of the restricted vector is sS.** -/
theorem lsum_restrD (b : Nat -> Nat) (x : Nat -> Bool) (n : Nat) : forall T : List Nat, Desc T -> AllLt n T ->
    lsum (restr T b) x n = sS b x T
  | [], _, _ => lsum_zero _ x n (fun _ _ => rfl)
  | i :: T, hd, ha => by
    have hA := allLt_desc i T hd
    have e : lsum (restr (i :: T) b) x n = lsum (fun j => restr T b j + cond (Nat.beq j i) (b i) 0) x n :=
      Found.Pnp2593.lsum_cA _ _ x n (fun j _ => by
        show cond (Nat.beq j i || memB j T) (b j) 0 = cond (memB j T) (b j) 0 + cond (Nat.beq j i) (b i) 0
        cases ej : Nat.beq j i with
        | false => show cond (memB j T) (b j) 0 = cond (memB j T) (b j) 0 + 0; rfl
        | true =>
          have ji : j = i := Nat.eq_of_beq_eq_true ej
          rw [ji, allLt_memB i T hA]; show b i = 0 + b i; exact (Nat.zero_add _).symm)
    rw [e, lsum_add, lsum_restrD b x n T (desc_tail i T hd) ha.2, lsum_single i (b i) x n ha.1]
    show sS b x T + cond (x i) (b i) 0 = cond (x i) (b i) 0 + sS b x T
    exact Nat.add_comm _ _

theorem ev_one_add (s : Nat) : ev (1 + s) = !(ev s) := by rw [Nat.add_comm]; exact ev_succ s

theorem ev_sS (x : Nat -> Bool) : forall T : List Nat,
    xor (!(ev (sS (fun _ => 1) x T))) (!(ev T.length)) = parY (fun i => !x i) T
  | [] => rfl
  | i :: T => by
    have ih := ev_sS x T
    show xor (!(ev (cond (x i) 1 0 + sS (fun _ => 1) x T))) (!(ev (T.length + 1))) = xor (!x i) (parY (fun i => !x i) T)
    rw [<- ih, ev_succ]
    cases x i with
    | false =>
      show xor (!(ev (0 + sS (fun _ => 1) x T))) _ = _
      rw [Nat.zero_add]
      cases ev (sS (fun _ => 1) x T) <;> cases ev T.length <;> rfl
    | true =>
      show xor (!(ev (1 + sS (fun _ => 1) x T))) _ = _
      rw [ev_one_add]
      cases ev (sS (fun _ => 1) x T) <;> cases ev T.length <;> rfl

/-- The MOD_2 gate: parity of the negated inputs over T. -/
def pg (T : List Nat) : Gate := (restr T (fun _ => 1), fun v => xor (!(ev v)) (!(ev T.length)))

theorem gval_pg (n : Nat) (x : Nat -> Bool) (T : List Nat) (hd : Desc T) (ha : AllLt n T) :
    gval n (pg T) x = parY (fun i => !x i) T := by
  show xor (!(ev (lsum (restr T (fun _ => 1)) x n))) (!(ev T.length)) = _
  rw [lsum_restrD _ x n T hd ha]; exact ev_sS x T

def mult (S T : List Nat) : List Gate := cond (ev (S.length + T.length)) [pg T] [pg T, pg T]

def hL (S : List Nat) : List (List Nat) -> List Gate
  | [] => []
  | T :: Ts => mult S T ++ hL S Ts

theorem cnt_app (n : Nat) (x : Nat -> Bool) : forall A B : List Gate, cnt n x (A ++ B) = cnt n x A + cnt n x B
  | [], _ => (Nat.zero_add _).symm
  | g :: A, B => by
    show cond (gval n g x) 1 0 + cnt n x (A ++ B) = cond (gval n g x) 1 0 + cnt n x A + cnt n x B
    rw [cnt_app n x A B]; lib_nat

theorem cnt_mult (n : Nat) (x : Nat -> Bool) (S T : List Nat) :
    ofN (cnt n x (mult S T)) = sg (S.length + T.length) (bit (gval n (pg T) x)) := by
  show ofN (cnt n x (cond (ev (S.length + T.length)) _ _)) = cond (ev (S.length + T.length)) _ _
  cases ev (S.length + T.length) with
  | true => show ofN (cond (gval n (pg T) x) 1 0 + 0) = _; rw [Nat.add_zero, ofN_c1]; rfl
  | false =>
    show ofN (cond (gval n (pg T) x) 1 0 + (cond (gval n (pg T) x) 1 0 + 0)) = neg (bit (gval n (pg T) x))
    cases gval n (pg T) x <;> rfl

theorem cnt_hLs (n : Nat) (x : Nat -> Bool) (S : List Nat) : forall Ts : List (List Nat),
    (forall T, List.Mem T Ts -> Desc T /\ AllLt n T) ->
    ofN (cnt n x (hL S Ts)) = sumL (fun T => sg (S.length + T.length) (bit (parY (fun i => !x i) T))) Ts
  | [], _ => rfl
  | T :: Ts, h => by
    show ofN (cnt n x (mult S T ++ hL S Ts)) = add _ (sumL _ Ts)
    rw [cnt_app, ofN_add, cnt_mult, cnt_hLs n x S Ts (fun T' hT => h T' (List.Mem.tail _ hT)),
      gval_pg n x T (h T (List.Mem.head _)).1 (h T (List.Mem.head _)).2]

/-- **The count of hL S mod 3 is AND over S of the negated inputs.** -/
theorem cnt_hL (n : Nat) (x : Nat -> Bool) (i : Nat) (S : List Nat) (hd : Desc (i :: S)) (ha : AllLt n (i :: S)) :
    ofN (cnt n x (hL (i :: S) (subsL (i :: S)))) = bit (andL (fun j => !x j) (i :: S)) := by
  rw [cnt_hLs n x (i :: S) _ (fun T hT => by
    obtain ⟨d1, a1⟩ := subs_props (i :: S) hd T hT
    exact ⟨d1, a1 n ha⟩)]
  rw [sumL_congr _ (fun T => sg (i :: S).length (sg T.length (bit (parY (fun j => !x j) T)))) (fun T => sg_sum _ _ _)]
  have lin : forall l : List (List Nat), sumL (fun T => sg (i :: S).length (sg T.length (bit (parY (fun j => !x j) T)))) l =
      sg (i :: S).length (sumL (fun T => sg T.length (bit (parY (fun j => !x j) T))) l) := fun l => by
    induction l with
    | nil => exact (sg_z _).symm
    | cons T l ih => show add _ (sumL _ l) = _; rw [ih]; show _ = sg _ (add _ _); rw [sg_add]
  rw [lin]
  exact and_par (fun j => !x j) i S

theorem len_subsL : forall S : List Nat, (subsL S).length = 2 ^ S.length
  | [] => rfl
  | i :: S => by
    show (subsL S ++ (subsL S).map _).length = 2 ^ (S.length + 1)
    rw [Found.Pnp2593.len_app', Found.Pnp2593.len_map', len_subsL S, Nat.pow_succ]; lib_nat

theorem len_hL (S : List Nat) : forall Ts : List (List Nat), (hL S Ts).length ≤ 2 * Ts.length
  | [] => Nat.le_refl 0
  | T :: Ts => by
    show (mult S T ++ hL S Ts).length ≤ 2 * (Ts.length + 1)
    rw [Found.Pnp2593.len_app']
    have m : (mult S T).length ≤ 2 := by
      show (cond (ev (S.length + T.length)) [pg T] [pg T, pg T]).length ≤ 2
      cases ev (S.length + T.length) with
      | true => exact Nat.le_succ 1
      | false => exact Nat.le_refl 2
    have e : 2 * (Ts.length + 1) = 2 + 2 * Ts.length := by lib_nat
    rw [e]; exact Nat.add_le_add m (len_hL S Ts)

theorem per_pg (T : List Nat) (v : Nat) : (pg T).2 (v + 2) = (pg T).2 v := rfl

end Found.Pnp2604

#print axioms Found.Pnp2604.sumL_app
#print axioms Found.Pnp2604.sumL_map
#print axioms Found.Pnp2604.sumL_congr
#print axioms Found.Pnp2604.sumL_neg
#print axioms Found.Pnp2604.sumL_add
#print axioms Found.Pnp2604.sg_neg
#print axioms Found.Pnp2604.sg_z
#print axioms Found.Pnp2604.sg_sum
#print axioms Found.Pnp2604.es_cons
#print axioms Found.Pnp2604.bit_not
#print axioms Found.Pnp2604.gs_cons
#print axioms Found.Pnp2604.neg_neg'
#print axioms Found.Pnp2604.and_par
#print axioms Found.Pnp2604.desc_tail
#print axioms Found.Pnp2604.allLt_tail
#print axioms Found.Pnp2604.subs_props
#print axioms Found.Pnp2604.lsum_add
#print axioms Found.Pnp2604.lsum_zero
#print axioms Found.Pnp2604.lsum_single
#print axioms Found.Pnp2604.lsum_restrD
#print axioms Found.Pnp2604.ev_one_add
#print axioms Found.Pnp2604.ev_sS
#print axioms Found.Pnp2604.gval_pg
#print axioms Found.Pnp2604.cnt_app
#print axioms Found.Pnp2604.cnt_mult
#print axioms Found.Pnp2604.cnt_hLs
#print axioms Found.Pnp2604.cnt_hL
#print axioms Found.Pnp2604.len_subsL
#print axioms Found.Pnp2604.len_hL
#print axioms Found.Pnp2604.per_pg
