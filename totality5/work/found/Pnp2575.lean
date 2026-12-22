/-
  T330 piece 2575. found/Pnp2575 -- W53 attack (d), step D6d: the restricted XOR is not a period-3 weight function.
  Let the XOR of subcube indicators of Ts equal F (weight of the first m coordinates) everywhere. Suppose that for
  every w some e <= 2 has F (w + e) different from F (w + e + 2^a). With free list u :: v :: L of length 2^a + 2
  inside [0, m), d + 1 = 2^a, and a consistent restriction rho leaving no live long term, setting u, v by hand at
  the base point gives three weights w, w+1, w+2, and the derivative along L (which vanishes, cd_tail2) equals
  F (w + e) xor F (w + e + 2^a) (Pnp2566.cd_sym, Pnp2564.dl_pow2): a contradiction (sym_contra). With
  Pnp2574 this is the conclusion of attack (d): no such Ts with Q^r |Ts| < (2F)^r (no_small).
    * restr_long, cnt_tail, disj_tail, cd_tail2, look_free, base_free, sym_contra, no_small.
  CIC dependence: none.
-/
import found.Pnp2574
namespace Found.Pnp2575
set_option autoImplicit false
open Found.Pnp2567 (Tm cntF)
open Found.Pnp2565 (cd ND xorL setT set_ne)
open Found.Pnp2568 (cntL)
open Found.Pnp2571 (Disj Cons iter_cons)
open Found.Pnp2572 (ind no_long cntL_zero)
open Found.Pnp2573 (cd_restr base base_agree look look_some)
open Found.Pnp2574 (cntL_le zero_of_lt)

theorem restr_long (d Q F f r : Nat) (hQ : Q + (d + 1) = 2 * F) (Ts : List Tm) (Fr : List Nat) (hnd : ND Fr)
    (hl : Fr.length = f + r) (hF : Fr.length ≤ F) (hs : Q ^ r * Ts.length < (2 * F) ^ r) :
    exists (rho : List (Nat × Bool)) (Fr' : List Nat), Fr'.length = f /\ ND Fr' /\
      (forall i, List.Mem i Fr' -> List.Mem i Fr) /\ Cons rho /\ Disj rho Fr' /\ cntL d rho Fr' Ts = 0 := by
  obtain ⟨rho, Fr', h1, h2, h3, h4, h5, h6⟩ := iter_cons d Q F hQ Ts f r Fr [] hnd hl hF
    (fun _ _ m => nomatch m) (fun _ m => nomatch m)
  exact ⟨rho, Fr', h1, h2, h3, h4, h5,
    zero_of_lt _ _ _ (Nat.le_trans h6 (Nat.mul_le_mul_left _ (cntL_le d [] Fr Ts))) hs⟩

theorem cnt_tail (K : List Nat) (j : Nat) (L : List Nat) : cntF K L ≤ cntF K (j :: L) := by
  show cntF K L ≤ cond (Found.Pnp2567.mb j K) 1 0 + cntF K L
  exact Nat.le_add_left _ _

theorem disj_tail (rho : List (Nat × Bool)) (u v : Nat) (L : List Nat) (h : Disj rho (u :: v :: L)) : Disj rho L :=
  fun q hq hm => h q hq (List.Mem.tail _ (List.Mem.tail _ hm))

/-- The derivative along L vanishes when the free list is u :: v :: L. -/
theorem cd_tail2 (d : Nat) (rho : List (Nat × Bool)) (u v : Nat) (L : List Nat) (hnd : ND (u :: v :: L))
    (hl : d < L.length) (hd : Disj rho (u :: v :: L)) (Ts : List Tm) (h0 : cntL d rho (u :: v :: L) Ts = 0)
    (x : Nat -> Bool) (hx : forall q, List.Mem q rho -> x q.1 = q.2) : cd L (xorL (Ts.map ind)) x = false :=
  cd_restr d rho L hnd.2.2 hl (disj_tail rho u v L hd) x hx Ts (fun T hT =>
    match no_long d rho (u :: v :: L) T (cntL_zero d rho (u :: v :: L) Ts h0 T hT) with
    | Or.inl k => Or.inl k
    | Or.inr s => Or.inr (Nat.le_trans (Nat.le_trans (cnt_tail T.1 v L) (cnt_tail T.1 u (v :: L))) s))

theorem base_free (rho : List (Nat × Bool)) (Fr : List Nat) (hd : Disj rho Fr) (i : Nat) (hi : List.Mem i Fr) :
    base rho (fun _ => false) i = false := by
  show (match look i rho with | some b => b | none => false) = false
  cases hl : look i rho with
  | some b => exact absurd hi (hd (i, b) (look_some i rho b hl))
  | none => rfl

theorem ne_of_mem (rho : List (Nat × Bool)) (Fr : List Nat) (hd : Disj rho Fr) (i : Nat) (hi : List.Mem i Fr)
    (q : Nat × Bool) (hq : List.Mem q rho) : q.1 ≠ i := fun e => hd q hq (by rw [e]; exact hi)

/-- **D6d: contradiction.** -/
theorem sym_contra (F : Nat -> Bool) (m a d : Nat) (hd1 : d + 1 = 2 ^ a) (Ts : List Tm)
    (hF : forall y, xorL (Ts.map ind) y = F (Found.Pnp2566.wt y m))
    (hF3 : forall w, exists e, e ≤ 2 /\ F (w + e) ≠ F (w + e + 2 ^ a))
    (rho : List (Nat × Bool)) (u v : Nat) (L : List Nat) (hnd : ND (u :: v :: L)) (hlen : L.length = 2 ^ a)
    (hm : forall i, List.Mem i (u :: v :: L) -> i < m) (hc : Cons rho) (hdj : Disj rho (u :: v :: L))
    (h0 : cntL d rho (u :: v :: L) Ts = 0) : False := by
  have hl : d < L.length := by rw [hlen, <- hd1]; exact Nat.lt_succ_self d
  let x0 := base rho (fun _ => false)
  have hx0 : forall q, List.Mem q rho -> x0 q.1 = q.2 := base_agree rho hc (fun _ => false)
  have hf0 : forall i, List.Mem i (u :: v :: L) -> x0 i = false := base_free rho _ hdj
  have hu : List.Mem u (u :: v :: L) := List.Mem.head _
  have hv : List.Mem v (u :: v :: L) := List.Mem.tail _ (List.Mem.head _)
  have hvu : v ≠ u := fun e => hnd.1 (by rw [<- e]; exact List.Mem.head _)
  have hLu : forall i, List.Mem i L -> i ≠ u := fun i hi e => hnd.1 (by rw [<- e]; exact List.Mem.tail _ hi)
  have hLv : forall i, List.Mem i L -> i ≠ v := fun i hi e => hnd.2.1 (by rw [<- e]; exact hi)
  have hiL : forall i, List.Mem i L -> List.Mem i (u :: v :: L) := fun i hi => List.Mem.tail _ (List.Mem.tail _ hi)
  -- the three points
  let x1 := setT x0 u
  let x2 := setT x1 v
  have hx1 : forall q, List.Mem q rho -> x1 q.1 = q.2 := fun q hq => by
    show setT x0 u q.1 = q.2
    rw [set_ne x0 u q.1 (ne_of_mem rho _ hdj u hu q hq)]; exact hx0 q hq
  have hx2 : forall q, List.Mem q rho -> x2 q.1 = q.2 := fun q hq => by
    show setT x1 v q.1 = q.2
    rw [set_ne x1 v q.1 (ne_of_mem rho _ hdj v hv q hq)]; exact hx1 q hq
  have hw1 : Found.Pnp2566.wt x1 m = Found.Pnp2566.wt x0 m + 1 := Found.Pnp2566.wt_set x0 u (hf0 u hu) m (hm u hu)
  have hx1v : x1 v = false := by show setT x0 u v = false; rw [set_ne x0 u v hvu]; exact hf0 v hv
  have hw2 : Found.Pnp2566.wt x2 m = Found.Pnp2566.wt x0 m + 2 := by
    show Found.Pnp2566.wt (setT x1 v) m = Found.Pnp2566.wt x0 m + 1 + 1
    rw [Found.Pnp2566.wt_set x1 v hx1v m (hm v hv), hw1]
  have hL0 : forall i, List.Mem i L -> i < m /\ x0 i = false := fun i hi => ⟨hm i (hiL i hi), hf0 i (hiL i hi)⟩
  have hL1 : forall i, List.Mem i L -> i < m /\ x1 i = false := fun i hi =>
    ⟨hm i (hiL i hi), by show setT x0 u i = false; rw [set_ne x0 u i (hLu i hi)]; exact hf0 i (hiL i hi)⟩
  have hL2 : forall i, List.Mem i L -> i < m /\ x2 i = false := fun i hi =>
    ⟨hm i (hiL i hi), by show setT x1 v i = false; rw [set_ne x1 v i (hLv i hi)]; exact (hL1 i hi).2⟩
  -- the key equation at a point
  have key : forall (x : Nat -> Bool) (e : Nat), (forall q, List.Mem q rho -> x q.1 = q.2) ->
      (forall i, List.Mem i L -> i < m /\ x i = false) -> Found.Pnp2566.wt x m = Found.Pnp2566.wt x0 m + e ->
      F (Found.Pnp2566.wt x0 m + e) = F (Found.Pnp2566.wt x0 m + e + 2 ^ a) := fun x e hx hxL hw => by
    have c1 := cd_tail2 d rho u v L hnd hl hdj Ts h0 x hx
    rw [Found.Pnp2566.cd_sym F m (xorL (Ts.map ind)) hF L x hnd.2.2 hxL, hlen, Found.Pnp2564.dl_pow2, hw] at c1
    exact Found.Pnp2564.eq_of_xor _ _ c1
  obtain ⟨e, he, hne⟩ := hF3 (Found.Pnp2566.wt x0 m)
  cases Found.Pnp2566.le_cases e 2 he with
  | inl e2 => rw [e2] at hne; exact hne (key x2 2 hx2 hL2 hw2)
  | inr e2 =>
    cases Found.Pnp2566.le_cases e 1 (Nat.le_of_lt_succ e2) with
    | inl e1 => rw [e1] at hne; exact hne (key x1 1 hx1 hL1 hw1)
    | inr e0 =>
      have : e = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ e0)
      rw [this] at hne; exact hne (key x0 0 hx0 hL0 rfl)

/-- **Attack (d) conclusion: few terms are impossible.** -/
theorem no_small (F : Nat -> Bool) (m a d Q G r : Nat) (hd1 : d + 1 = 2 ^ a) (hQ : Q + (d + 1) = 2 * G)
    (Ts : List Tm) (hF : forall y, xorL (Ts.map ind) y = F (Found.Pnp2566.wt y m))
    (hF3 : forall w, exists e, e ≤ 2 /\ F (w + e) ≠ F (w + e + 2 ^ a))
    (Fr : List Nat) (hnd : ND Fr) (hl : Fr.length = (2 ^ a + 2) + r) (hG : Fr.length ≤ G)
    (hm : forall i, List.Mem i Fr -> i < m) (hs : Q ^ r * Ts.length < (2 * G) ^ r) : False := by
  obtain ⟨rho, Fr', h1, h2, h3, h4, h5, h6⟩ := restr_long d Q G (2 ^ a + 2) r hQ Ts Fr hnd hl hG hs
  cases Fr' with
  | nil => exact Nat.noConfusion h1
  | cons u t =>
    cases t with
    | nil => exact Nat.noConfusion (Nat.succ.inj h1)
    | cons v L =>
    exact sym_contra F m a d hd1 Ts hF hF3 rho u v L h2 (Nat.succ.inj (Nat.succ.inj h1))
      (fun i hi => hm i (h3 i hi)) h4 h5 h6

end Found.Pnp2575

#print axioms Found.Pnp2575.restr_long
#print axioms Found.Pnp2575.cnt_tail
#print axioms Found.Pnp2575.disj_tail
#print axioms Found.Pnp2575.cd_tail2
#print axioms Found.Pnp2575.base_free
#print axioms Found.Pnp2575.ne_of_mem
#print axioms Found.Pnp2575.sym_contra
#print axioms Found.Pnp2575.no_small
