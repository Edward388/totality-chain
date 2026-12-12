/-
  T330 piece 196. found/Pnp196 -- the width lower bound for Tseitin formulas
  (Ben-Sasson--Wigderson, Theorem 4.4 form) under an expansion hypothesis.

    * del s c: the set s without vertex c (one smaller when c is in s);
    * min_set: among the sets implying a clause there is one of least size (found by the
      decision exS, so no classical logic);
    * bound: if s implies D with least size, every edge with one end in s and one end outside
      is a variable of D (flip that edge in an assignment that satisfies s without its end);
    * bnd E s: the number of edges crossing s; bnd_le: bnd E s <= |D|;
    * width: on a connected loop-free graph whose axioms are implied by single vertices, if every
      set s with m <= 3|s| <= 2m has at least e crossing edges, every resolution refutation has
      width at least e.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp195

namespace Found.Pnp196

open Found.RootComp (Lit Clause CNF evalClause evalLit)
open Found.Pnp8 (allBits InL allBits_len allBits_complete)
open Found.Pnp1 (read)
open Found.Pnp62 (memC RProof beq_refl)
open Found.Pnp65 (bv)
open Found.Pnp177 (wd)
open Found.Pnp191 (asg asg_ge)
open Found.Pnp189 (bx bx_false Edges NoLoop edgeAt indW Walk beq_ne)
open Found.Pnp190 (viol Conn viol_flip)
open Found.Pnp194 (allU_of satB impB sat_viol imp_use asg_read len_read viol_read sz bv_or_le)
open Found.Pnp195 (exS exS_true exS_false nil_big medium)

/-! ## Removing a vertex -/

def del : List Bool -> Nat -> List Bool
  | [], _ => []
  | _ :: s, 0 => false :: s
  | b :: s, u + 1 => b :: del s u

theorem asg_del_ne : forall (s : List Bool) (c u : Nat), Not (u = c) -> asg (del s c) u = asg s u
  | [], _, _, _ => rfl
  | _ :: _, 0, 0, h => absurd rfl h
  | _ :: _, 0, _ + 1, _ => rfl
  | _ :: _, _ + 1, 0, _ => rfl
  | _ :: s, c + 1, u + 1, h => asg_del_ne s c u (fun t => h (congrArg Nat.succ t))

theorem sz_del : forall (s : List Bool) (c : Nat), asg s c = true -> sz (del s c) + 1 = sz s
  | [], _, h => Bool.noConfusion h
  | b :: s, 0, h => by
    have hb : b = true := h
    show bv false + sz s + 1 = bv b + sz s
    rw [hb]
    show 0 + sz s + 1 = 1 + sz s
    rw [Nat.zero_add, Nat.add_comm]
  | b :: s, c + 1, h => by
    show bv b + sz (del s c) + 1 = bv b + sz s
    rw [Nat.add_assoc, sz_del s c h]

theorem sz_del_lt (s : List Bool) (c : Nat) (h : asg s c = true) : sz (del s c) < sz s :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_eq (sz_del s c h))

/-! ## Clauses avoiding a variable -/

def varIn (j : Nat) : Clause -> Bool
  | [] => false
  | l :: D => Nat.beq l.2 j || varIn j D

theorem eval_congr (a b : Nat -> Bool) (j : Nat) (h : forall i, Not (i = j) -> a i = b i) :
    forall D : Clause, varIn j D = false -> evalClause a D = evalClause b D
  | [], _ => rfl
  | l :: D, hv => by
    have h' : (Nat.beq l.2 j || varIn j D) = false := hv
    cases e1 : Nat.beq l.2 j with
    | true => rw [e1] at h'; exact Bool.noConfusion h'
    | false =>
      rw [e1] at h'
      have hl : a l.2 = b l.2 := h l.2 (fun t => by rw [t, beq_refl] at e1; exact Bool.noConfusion e1)
      have el : evalLit a l = evalLit b l := by
        show (match l.1 with | true => a l.2 | false => !(a l.2)) =
          (match l.1 with | true => b l.2 | false => !(b l.2))
        rw [hl]
      show (evalLit a l || evalClause a D) = (evalLit b l || evalClause b D)
      rw [el, eval_congr a b j h D h']

/-! ## Failure of an implication -/

theorem allL_false (g : List Bool -> Bool) : forall A, Found.Pnp194.allL g A = false ->
    Exists fun x => InL x A /\ g x = false
  | [], h => Bool.noConfusion h
  | y :: A, h => by
    have h' : (g y && Found.Pnp194.allL g A) = false := h
    cases e : g y with
    | false => exact Exists.intro y (And.intro (Or.inl rfl) e)
    | true =>
      rw [e] at h'
      cases allL_false g A h' with
      | intro x hx => exact Exists.intro x (And.intro (Or.inr hx.1) hx.2)

section
variable (E : Edges) (chi : Nat -> Bool) (m : Nat)

theorem imp_false (s : List Bool) (D : Clause) (h : impB E chi m s D = false) :
    Exists fun x => InL x (allBits E.length) /\ satB E chi m s x = true /\ evalClause (asg x) D = false := by
  cases allL_false _ _ h with
  | intro x hx =>
    have hg : (!(satB E chi m s x) || evalClause (asg x) D) = false := hx.2
    cases es : satB E chi m s x with
    | false => rw [es] at hg; exact Bool.noConfusion hg
    | true =>
      rw [es] at hg
      exact Exists.intro x (And.intro hx.1 (And.intro es hg))

/-! ## Least implying sets -/

theorem min_set (D : Clause) : forall (n : Nat) (s : List Bool), sz s <= n -> impB E chi m s D = true ->
    Exists fun s0 => impB E chi m s0 D = true /\ sz s0 <= sz s /\
      forall s', sz s' < sz s0 -> impB E chi m s' D = false := by
  intro n
  induction n with
  | zero =>
    intro s hn hs
    refine Exists.intro s (And.intro hs (And.intro (Nat.le_refl _) (fun s' h' => ?_)))
    exact absurd (Nat.lt_of_lt_of_le h' hn) (Nat.not_lt_zero _)
  | succ n ih =>
    intro s hn hs
    have dc : forall a b, a <= b -> Nat.blt b (sz s) = true -> Nat.blt a (sz s) = true := fun _ _ hab h =>
      Nat.ble_eq_true_of_le (Nat.le_trans (Nat.succ_le_succ hab) (Nat.le_of_ble_eq_true h))
    cases e : exS E chi m (fun k => Nat.blt k (sz s)) D with
    | true =>
      cases exS_true E chi m _ D e with
      | intro s1 h1 =>
        have lt : sz s1 < sz s := Nat.le_of_ble_eq_true h1.1
        cases ih s1 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt hn)) h1.2 with
        | intro s0 h0 =>
          exact Exists.intro s0 (And.intro h0.1 (And.intro (Nat.le_trans h0.2.1 (Nat.le_of_lt lt)) h0.2.2))
    | false =>
      refine Exists.intro s (And.intro hs (And.intro (Nat.le_refl _) (fun s' h' => ?_)))
      cases ei : impB E chi m s' D with
      | false => rfl
      | true =>
        have t := exS_false E chi m _ dc D e s' ei
        have t' : Nat.blt (sz s') (sz s) = true := Nat.ble_eq_true_of_le h'
        rw [t] at t'
        exact Bool.noConfusion t'

/-! ## The boundary lemma -/

theorem bound (hl : NoLoop E) (s : List Bool) (D : Clause) (hs : impB E chi m s D = true)
    (hmin : forall s', sz s' < sz s -> impB E chi m s' D = false)
    (j c d : Nat) (he : edgeAt E j = some (c, d) \/ edgeAt E j = some (d, c))
    (hc : asg s c = true) (hd : asg s d = false) : varIn j D = true := by
  cases ev : varIn j D with
  | true => rfl
  | false =>
    have hdc : Not (d = c) := fun t => by rw [t, hc] at hd; exact Bool.noConfusion hd
    cases imp_false E chi m (del s c) D (hmin _ (sz_del_lt s c hc)) with
    | intro x hx =>
      have hdel : forall u, u < m -> Not (u = c) -> asg s u = true -> viol E chi (asg x) u = false :=
        fun u hu huc hsu => sat_viol E chi m (del s c) x hx.2.1 u hu (by rw [asg_del_ne s c u huc]; exact hsu)
      have hvc : viol E chi (asg x) c = true := by
        cases e0 : viol E chi (asg x) c with
        | true => rfl
        | false =>
          have t := imp_use E chi m s D hs x hx.1 (allU_of _ m (fun u hu => by
            show (!(asg s u) || !(viol E chi (asg x) u)) = true
            cases es : asg s u with
            | false => rfl
            | true =>
              cases Nat.decEq u c with
              | isTrue huc => rw [huc, e0]; rfl
              | isFalse huc => rw [hdel u hu huc es]; rfl))
          rw [hx.2.2] at t
          exact Bool.noConfusion t
      let g : Nat -> Bool := fun i => bx (asg x i) (indW [j] i)
      let x' := read g 0 E.length
      have hx' : InL x' (allBits E.length) := by
        have t0 := allBits_complete x'
        rw [len_read] at t0
        exact t0
      have w : Walk E c [j] d := Walk.cons c d d j [] he (Walk.nil d)
      have hsat : satB E chi m s x' = true := allU_of _ m (fun u hu => by
        show (!(asg s u) || !(viol E chi (asg x') u)) = true
        cases es : asg s u with
        | false => rfl
        | true =>
          show (false || !(viol E chi (asg (read g 0 E.length)) u)) = true
          rw [viol_read E chi g u, viol_flip E hl chi (asg x) c d [j] w u]
          cases Nat.decEq u c with
          | isTrue huc =>
            rw [huc, hvc, beq_refl, beq_ne d c hdc]
            rfl
          | isFalse huc =>
            have hud : Not (d = u) := fun t => by rw [t, es] at hd; exact Bool.noConfusion hd
            rw [beq_ne c u (fun t => huc t.symm), beq_ne d u hud, hdel u hu huc es]
            rfl)
      have t1 := imp_use E chi m s D hs x' hx' hsat
      have lx : x.length = E.length := allBits_len _ x hx.1
      have agree : forall i, Not (i = j) -> asg x' i = asg x i := fun i hij => by
        cases Nat.lt_or_ge i E.length with
        | inl lt =>
          show asg (read g 0 E.length) i = asg x i
          rw [asg_read g E.length i lt]
          show bx (asg x i) (bx (Nat.beq i j) false) = asg x i
          rw [beq_ne i j hij]
          exact bx_false (asg x i)
        | inr ge =>
          have l' : x'.length = E.length := len_read g E.length 0
          rw [asg_ge x' i (by rw [l']; exact ge), asg_ge x i (by rw [lx]; exact ge)]
      rw [eval_congr _ _ j agree D ev, hx.2.2] at t1
      exact Bool.noConfusion t1

end

/-! ## Counting crossing edges -/

def cnt (f : Nat -> Bool) : Nat -> Nat
  | 0 => 0
  | n + 1 => cnt f n + bv (f n)

theorem cnt_le_of (f g : Nat -> Bool) (h : forall i, f i = true -> g i = true) : forall n, cnt f n <= cnt g n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    show cnt f n + bv (f n) <= cnt g n + bv (g n)
    refine Nat.add_le_add (cnt_le_of f g h n) ?_
    cases ef : f n with
    | false => exact Nat.zero_le _
    | true => rw [h n ef]; exact Nat.le_refl _

theorem cnt_or (f g : Nat -> Bool) : forall n, cnt (fun i => f i || g i) n <= cnt f n + cnt g n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    show cnt (fun i => f i || g i) n + bv (f n || g n) <= (cnt f n + bv (f n)) + (cnt g n + bv (g n))
    rw [Found.Pnp185.add4']
    exact Nat.add_le_add (cnt_or f g n) (bv_or_le _ _)

theorem cnt_beq (v : Nat) : forall n, cnt (fun i => Nat.beq v i) n <= 1 /\
    (n <= v -> cnt (fun i => Nat.beq v i) n = 0)
  | 0 => And.intro (Nat.zero_le 1) (fun _ => rfl)
  | n + 1 => by
    have ih := cnt_beq v n
    cases e : Nat.beq v n with
    | true =>
      have hv : v = n := Found.Pnp2.beq_eq v n e
      have z : cnt (fun i => Nat.beq v i) n = 0 := ih.2 (Nat.le_of_eq hv.symm)
      refine And.intro ?_ (fun h => absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (hv ▸ h)) (Nat.lt_irrefl n))
      show cnt (fun i => Nat.beq v i) n + bv (Nat.beq v n) <= 1
      rw [z, e]
      exact Nat.le_refl _
    | false =>
      have k : cnt (fun i => Nat.beq v i) (n + 1) = cnt (fun i => Nat.beq v i) n := by
        show cnt (fun i => Nat.beq v i) n + bv (Nat.beq v n) = cnt (fun i => Nat.beq v i) n
        rw [e]
        rfl
      rw [k]
      exact And.intro ih.1 (fun h => ih.2 (Nat.le_of_succ_le h))

theorem cnt_false : forall n, cnt (fun _ => false) n = 0
  | 0 => rfl
  | n + 1 => by
    show cnt (fun _ => false) n + 0 = 0
    rw [cnt_false n]

theorem cnt_var (n : Nat) : forall D : Clause, cnt (fun j => varIn j D) n <= D.length
  | [] => Nat.le_of_eq (cnt_false n)
  | l :: D => by
    have t := cnt_or (fun i => Nat.beq l.2 i) (fun i => varIn i D) n
    refine Nat.le_trans t ?_
    show _ <= D.length + 1
    rw [Nat.add_comm D.length 1]
    exact Nat.add_le_add (cnt_beq l.2 n).1 (cnt_var n D)

def crossO (s : List Bool) : Option (Nat × Nat) -> Bool
  | none => false
  | some e => bx (asg s e.1) (asg s e.2)

def crossB (E : Edges) (s : List Bool) (j : Nat) : Bool := crossO s (edgeAt E j)

/-- The number of edges with exactly one end in s. -/
def bnd (E : Edges) (s : List Bool) : Nat := cnt (crossB E s) E.length

/-- Expansion: every set of size between m/3 and 2m/3 has at least e crossing edges. -/
def Exp (E : Edges) (m e : Nat) : Prop :=
  forall s : List Bool, m <= 3 * sz s -> 3 * sz s <= 2 * m -> e <= bnd E s

section
variable (E : Edges) (chi : Nat -> Bool) (m : Nat)

theorem bnd_le (hl : NoLoop E) (s : List Bool) (D : Clause) (hs : impB E chi m s D = true)
    (hmin : forall s', sz s' < sz s -> impB E chi m s' D = false) : bnd E s <= D.length := by
  refine Nat.le_trans (cnt_le_of (crossB E s) (fun j => varIn j D) (fun j hj => ?_) E.length) (cnt_var E.length D)
  show varIn j D = true
  have hj' : crossO s (edgeAt E j) = true := hj
  cases h : edgeAt E j with
  | none => rw [h] at hj'; exact Bool.noConfusion hj'
  | some ed =>
    cases ed with
    | mk a b =>
      rw [h] at hj'
      have hb : bx (asg s a) (asg s b) = true := hj'
      cases ea : asg s a with
      | false =>
        cases eb : asg s b with
        | false => rw [ea, eb] at hb; exact Bool.noConfusion hb
        | true => exact bound E chi m hl s D hs hmin j b a (Or.inr h) eb ea
      | true =>
        cases eb : asg s b with
        | false => exact bound E chi m hl s D hs hmin j a b (Or.inl h) ea eb
        | true => rw [ea, eb] at hb; exact Bool.noConfusion hb

theorem le_three (k : Nat) : k <= 3 * k := by
  have t : 3 * k = 2 * k + k := Nat.succ_mul 2 k
  rw [t]
  exact Nat.le_add_left k (2 * k)

/-- The width lower bound for Tseitin-type refutations. -/
theorem width (hl : NoLoop E) (hc : forall t, t < m -> Conn E m t) (hm : 2 <= m) (F : CNF)
    (hax : forall C, memC C F = true -> Exists fun u => u < m /\
      forall a : Nat -> Bool, viol E chi a u = false -> evalClause a C = true)
    (e : Nat) (hexp : Exp E m e) (p : RProof F []) : e <= wd p := by
  cases medium E chi m F hm hax [] p (fun s h => Nat.le_trans (nil_big E chi m hl hc s h) (le_three _)) with
  | intro D hD =>
    cases hD.2.1 with
    | intro s hs =>
      cases min_set E chi m D (sz s) s (Nat.le_refl _) hs.2 with
      | intro s0 h0 =>
        have big : m <= 3 * sz s0 := hD.2.2 s0 h0.1
        have small : 3 * sz s0 <= 2 * m := Nat.le_trans (Nat.mul_le_mul_left 3 h0.2.1) hs.1
        exact Nat.le_trans (hexp s0 big small) (Nat.le_trans (bnd_le E chi m hl s0 D h0.1 h0.2.2) hD.1)

end

end Found.Pnp196

#print axioms Found.Pnp196.asg_del_ne
#print axioms Found.Pnp196.sz_del
#print axioms Found.Pnp196.sz_del_lt
#print axioms Found.Pnp196.eval_congr
#print axioms Found.Pnp196.allL_false
#print axioms Found.Pnp196.imp_false
#print axioms Found.Pnp196.min_set
#print axioms Found.Pnp196.bound
#print axioms Found.Pnp196.cnt_le_of
#print axioms Found.Pnp196.cnt_or
#print axioms Found.Pnp196.cnt_beq
#print axioms Found.Pnp196.cnt_false
#print axioms Found.Pnp196.cnt_var
#print axioms Found.Pnp196.bnd_le
#print axioms Found.Pnp196.le_three
#print axioms Found.Pnp196.width
