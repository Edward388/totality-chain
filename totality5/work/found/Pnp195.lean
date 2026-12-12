/-
  T330 piece 195. found/Pnp195 -- the complexity measure of Ben-Sasson--Wigderson for
  Tseitin constraints: implication along a refutation and a medium clause.

    * imp_res: sets implying the premises of a resolution step together imply the resolvent;
    * imp_ax: a clause implied by the constraint of one vertex u < m is implied by {u};
    * nil_big: a set implying the empty clause has at least m vertices;
    * tr: the set cut to the vertices below m (length m, no larger, same implications);
    * exS: whether some set of length m with size in a downward closed range implies C, with
      exS_true, exS_false (decided by enumeration, so no classical logic);
    * medium: in a refutation whose axioms are implied by single vertices (m >= 2), some
      clause D of width at most the width of the refutation is implied by a set of size at most
      2m/3 and by no set of size below m/3.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp194

namespace Found.Pnp195

open Found.RootComp (Lit Clause CNF evalClause)
open Found.Pnp8 (allBits InL allBits_len allBits_complete)
open Found.Pnp1 (read)
open Found.Pnp62 (memC RProof ResOK res_sound)
open Found.Pnp65 (bv)
open Found.Pnp177 (wd mx le_mx_l le_mx_r len_le_wd)
open Found.Pnp191 (asg read_shift)
open Found.Pnp189 (Edges NoLoop)
open Found.Pnp190 (viol Conn)
open Found.Pnp194 (allU allU_true allU_of allL allL_true allL_of satB impB sat_viol imp_use imp_of
  asg_read len_read cntT sz uni sing asg_uni sz_uni asg_sing sz_sing miss proper_sat)

section
variable (E : Edges) (chi : Nat -> Bool) (m : Nat)

theorem sat_sub (s t x : List Bool) (hst : forall u, asg s u = true -> asg t u = true)
    (h : satB E chi m t x = true) : satB E chi m s x = true :=
  allU_of _ m (fun u hu => by
    cases e : asg s u with
    | false => rfl
    | true =>
      show (false || !(viol E chi (asg x) u)) = true
      rw [sat_viol E chi m t x h u hu (hst u e)]
      rfl)

theorem imp_res (s1 s2 : List Bool) (C1 C2 R : Clause) (v : Nat) (hr : ResOK C1 C2 v R)
    (h1 : impB E chi m s1 C1 = true) (h2 : impB E chi m s2 C2 = true) : impB E chi m (uni s1 s2) R = true :=
  imp_of E chi m _ R (fun x hx hs => by
    have a1 := imp_use E chi m s1 C1 h1 x hx (sat_sub E chi m s1 (uni s1 s2) x
      (fun u e => by rw [asg_uni, e]; rfl) hs)
    have a2 := imp_use E chi m s2 C2 h2 x hx (sat_sub E chi m s2 (uni s1 s2) x
      (fun u e => by rw [asg_uni, e]; cases asg s1 u <;> rfl) hs)
    exact res_sound (asg x) C1 C2 R v hr a1 a2)

theorem imp_ax (u : Nat) (hu : u < m) (C : Clause)
    (h : forall a : Nat -> Bool, viol E chi a u = false -> evalClause a C = true) :
    impB E chi m (sing u) C = true :=
  imp_of E chi m _ C (fun x _ hs => h (asg x) (sat_viol E chi m _ x hs u hu (by
    rw [asg_sing, Found.Pnp62.beq_refl])))

theorem nil_big (hl : NoLoop E) (hc : forall t, t < m -> Conn E m t) (s : List Bool)
    (h : impB E chi m s [] = true) : m <= sz s := by
  cases Nat.lt_or_ge (sz s) m with
  | inr t => exact t
  | inl t =>
    cases miss s m t with
    | intro w hw =>
      cases proper_sat E chi m hl hc s w hw.1 hw.2 with
      | intro x hx =>
        have e := imp_use E chi m s [] h x hx.1 hx.2
        exact Bool.noConfusion e

/-! ## Cutting a set to m vertices -/

def tr (s : List Bool) : List Bool := read (asg s) 0 m

theorem asg_tr (s : List Bool) (u : Nat) (hu : u < m) : asg (tr m s) u = asg s u := asg_read (asg s) m u hu

theorem sz_read_false : forall (k n : Nat), sz (read (asg []) k n) = 0
  | _, 0 => rfl
  | k, n + 1 => by
    show bv false + sz (read (asg []) (k + 1) n) = 0
    rw [sz_read_false (k + 1) n]
    rfl

theorem sz_tr : forall (s : List Bool) (n : Nat), sz (read (asg s) 0 n) <= sz s
  | [], n => by rw [sz_read_false]; exact Nat.zero_le _
  | b :: s, 0 => Nat.zero_le _
  | b :: s, n + 1 => by
    show bv b + sz (read (asg (b :: s)) (0 + 1) n) <= bv b + sz s
    rw [read_shift]
    exact Nat.add_le_add_left (sz_tr s n) _

theorem allU_congr (f g : Nat -> Bool) : forall n, (forall u, u < n -> f u = g u) -> allU f n = allU g n
  | 0, _ => rfl
  | n + 1, h => by
    show (allU f n && f n) = (allU g n && g n)
    rw [allU_congr f g n (fun u hu => h u (Nat.lt_succ_of_lt hu)), h n (Nat.lt_succ_self n)]

theorem allL_congr (f g : List Bool -> Bool) (h : forall x, f x = g x) : forall A, allL f A = allL g A
  | [] => rfl
  | x :: A => by
    show (f x && allL f A) = (g x && allL g A)
    rw [h x, allL_congr f g h A]

theorem imp_tr (s : List Bool) (C : Clause) : impB E chi m (tr m s) C = impB E chi m s C := by
  unfold impB
  apply allL_congr
  intro x
  have e : satB E chi m (tr m s) x = satB E chi m s x :=
    allU_congr _ _ m (fun u hu => by rw [asg_tr m s u hu])
  rw [e]

theorem tr_in (s : List Bool) : InL (tr m s) (allBits m) := by
  have t := allBits_complete (tr m s)
  unfold tr at t
  rw [len_read] at t
  exact t

/-! ## Deciding small implying sets -/

def anyL (g : List Bool -> Bool) : List (List Bool) -> Bool
  | [] => false
  | x :: A => g x || anyL g A

theorem anyL_true (g : List Bool -> Bool) : forall A, anyL g A = true -> Exists fun x => g x = true
  | [], h => Bool.noConfusion h
  | x :: A, h => by
    have h' : (g x || anyL g A) = true := h
    cases e : g x with
    | true => exact Exists.intro x e
    | false => rw [e] at h'; exact anyL_true g A h'

theorem anyL_false (g : List Bool -> Bool) : forall A, anyL g A = false -> forall x, InL x A -> g x = false
  | [], _, _, h => nomatch h
  | y :: A, h, x, hx => by
    have h' : (g y || anyL g A) = false := h
    cases e : g y with
    | true => rw [e] at h'; exact Bool.noConfusion h'
    | false =>
      rw [e] at h'
      cases hx with
      | inl ex => rw [ex]; exact e
      | inr t => exact anyL_false g A h' x t

def exS (q : Nat -> Bool) (C : Clause) : Bool := anyL (fun s => q (sz s) && impB E chi m s C) (allBits m)

theorem exS_true (q : Nat -> Bool) (C : Clause) (h : exS E chi m q C = true) :
    Exists fun s => q (sz s) = true /\ impB E chi m s C = true := by
  cases anyL_true _ _ h with
  | intro s hs =>
    cases e1 : q (sz s) with
    | false => rw [e1] at hs; exact Bool.noConfusion hs
    | true =>
      rw [e1] at hs
      exact Exists.intro s (And.intro e1 hs)

theorem exS_false (q : Nat -> Bool) (hq : forall a b, a <= b -> q b = true -> q a = true) (C : Clause)
    (h : exS E chi m q C = false) (s : List Bool) (hs : impB E chi m s C = true) : q (sz s) = false := by
  cases e : q (sz s) with
  | false => rfl
  | true =>
    have t := anyL_false _ _ h (tr m s) (tr_in m s)
    have e' : q (sz (tr m s)) = true := hq _ _ (sz_tr s m) e
    rw [e', imp_tr E chi m s C, hs] at t
    exact Bool.noConfusion t

/-! ## A medium clause -/

def qMed (k : Nat) : Bool := Nat.ble (3 * k) (2 * m)

def qSmall (k : Nat) : Bool := Nat.blt (3 * k) m

theorem qMed_dc : forall a b, a <= b -> qMed m b = true -> qMed m a = true := fun _ _ hab h =>
  Nat.ble_eq_true_of_le (Nat.le_trans (Nat.mul_le_mul_left 3 hab) (Nat.le_of_ble_eq_true h))

theorem qSmall_dc : forall a b, a <= b -> qSmall m b = true -> qSmall m a = true := fun _ _ hab h =>
  Nat.ble_eq_true_of_le (Nat.le_trans (Nat.succ_le_succ (Nat.mul_le_mul_left 3 hab)) (Nat.le_of_ble_eq_true h))

theorem not_small (k : Nat) (h : qSmall m k = false) : m <= 3 * k := by
  cases Nat.lt_or_ge (3 * k) m with
  | inr t => exact t
  | inl t =>
    have u : qSmall m k = true := Nat.ble_eq_true_of_le t
    rw [h] at u
    exact Bool.noConfusion u

theorem two_small (a b : Nat) (ha : 3 * a < m) (hb : 3 * b < m) : 3 * (a + b) <= 2 * m := by
  rw [Nat.mul_add, Nat.two_mul]
  exact Nat.add_le_add (Nat.le_of_lt ha) (Nat.le_of_lt hb)

/-- A medium clause in a refutation. -/
theorem medium (F : CNF) (hm : 2 <= m)
    (hax : forall C, memC C F = true -> Exists fun u => u < m /\
      forall a : Nat -> Bool, viol E chi a u = false -> evalClause a C = true) :
    forall (C : Clause) (p : RProof F C), (forall s, impB E chi m s C = true -> m <= 3 * sz s) ->
      Exists fun D : Clause => D.length <= wd p /\
        (Exists fun s => 3 * sz s <= 2 * m /\ impB E chi m s D = true) /\
        (forall s, impB E chi m s D = true -> m <= 3 * sz s) := by
  intro C p
  induction p with
  | ax C h =>
    intro hbig
    cases hax C h with
    | intro u hu =>
      refine Exists.intro C (And.intro (Nat.le_refl _) (And.intro ?_ hbig))
      refine Exists.intro (sing u) (And.intro ?_ (imp_ax E chi m u hu.1 C hu.2))
      rw [sz_sing]
      exact Nat.le_trans (Nat.le_of_ble_eq_true rfl : 3 * 1 <= 2 * 2) (Nat.mul_le_mul_left 2 hm)
  | res C1 C2 R v p1 p2 h ih1 ih2 =>
    intro hbig
    have w1 : wd p1 <= wd (RProof.res C1 C2 R v p1 p2 h) := Nat.le_trans (le_mx_l _ _) (le_mx_l _ _)
    have w2 : wd p2 <= wd (RProof.res C1 C2 R v p1 p2 h) := Nat.le_trans (le_mx_r _ _) (le_mx_l _ _)
    cases eR : exS E chi m (qMed m) R with
    | true =>
      cases exS_true E chi m _ R eR with
      | intro s hs =>
        exact Exists.intro R (And.intro (len_le_wd _) (And.intro
          (Exists.intro s (And.intro (Nat.le_of_ble_eq_true hs.1) hs.2)) hbig))
    | false =>
      cases e1 : exS E chi m (qSmall m) C1 with
      | false =>
        cases ih1 (fun s hs => not_small m _ (exS_false E chi m _ (qSmall_dc m) C1 e1 s hs)) with
        | intro D hD => exact Exists.intro D (And.intro (Nat.le_trans hD.1 w1) hD.2)
      | true =>
        cases e2 : exS E chi m (qSmall m) C2 with
        | false =>
          cases ih2 (fun s hs => not_small m _ (exS_false E chi m _ (qSmall_dc m) C2 e2 s hs)) with
          | intro D hD => exact Exists.intro D (And.intro (Nat.le_trans hD.1 w2) hD.2)
        | true =>
          cases exS_true E chi m _ C1 e1 with
          | intro s1 h1 =>
            cases exS_true E chi m _ C2 e2 with
            | intro s2 h2 =>
              have hu := imp_res E chi m s1 s2 C1 C2 R v h h1.2 h2.2
              have hsz : 3 * sz (uni s1 s2) <= 2 * m :=
                Nat.le_trans (Nat.mul_le_mul_left 3 (sz_uni s1 s2))
                  (two_small m _ _ (Nat.le_of_ble_eq_true h1.1) (Nat.le_of_ble_eq_true h2.1))
              have t := exS_false E chi m _ (qMed_dc m) R eR (uni s1 s2) hu
              have t' : qMed m (sz (uni s1 s2)) = true := Nat.ble_eq_true_of_le hsz
              rw [t] at t'
              exact Bool.noConfusion t'

end

end Found.Pnp195

#print axioms Found.Pnp195.sat_sub
#print axioms Found.Pnp195.imp_res
#print axioms Found.Pnp195.imp_ax
#print axioms Found.Pnp195.nil_big
#print axioms Found.Pnp195.asg_tr
#print axioms Found.Pnp195.sz_read_false
#print axioms Found.Pnp195.sz_tr
#print axioms Found.Pnp195.allU_congr
#print axioms Found.Pnp195.allL_congr
#print axioms Found.Pnp195.imp_tr
#print axioms Found.Pnp195.tr_in
#print axioms Found.Pnp195.anyL_true
#print axioms Found.Pnp195.anyL_false
#print axioms Found.Pnp195.exS_true
#print axioms Found.Pnp195.exS_false
#print axioms Found.Pnp195.qMed_dc
#print axioms Found.Pnp195.qSmall_dc
#print axioms Found.Pnp195.not_small
#print axioms Found.Pnp195.two_small
#print axioms Found.Pnp195.medium
