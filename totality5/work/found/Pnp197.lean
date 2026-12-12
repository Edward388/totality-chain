/-
  T330 piece 197. found/Pnp197 -- the Tseitin CNF of a graph with charges and its width lower
  bound.

    * clG u y k E: the clause over the edges at u that is false exactly where the edge variables
      agree with y; clG_false, clG_par (a falsifying assignment has the parity of y at u);
    * ts E chi m: for every vertex u < m and every edge assignment y of length |E| violating the
      charge at u, the clause clG u (asg y) 0 E;
    * ts_ax: every clause of ts is implied by the constraint of one vertex u < m;
    * ts_sat: an assignment satisfying ts satisfies every vertex constraint, so ts_unsat: with odd
      total charge ts is unsatisfiable;
    * ts_width: on a connected loop-free graph with expansion Exp E m e, every resolution
      refutation of ts has width at least e.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp196

namespace Found.Pnp197

open Found.RootComp (Lit Clause CNF evalClause evalLit evalCNF)
open Found.Pnp8 (allBits InL allBits_complete)
open Found.Pnp1 (read)
open Found.Pnp62 (memC RProof beqCl_eq)
open Found.Pnp177 (wd)
open Found.Pnp191 (asg)
open Found.Pnp189 (bx Edges NoLoop parL incB)
open Found.Pnp190 (viol Conn InV xorU unsat_odd)
open Found.Pnp194 (asg_read len_read viol_read)
open Found.Pnp196 (Exp width)

theorem and_f (b : Bool) : (b && false) = false := by cases b <;> rfl

def clG (u : Nat) (y : Nat -> Bool) : Nat -> Edges -> Clause
  | _, [] => []
  | k, e :: E => cond (incB u e) ((!(y k), k) :: clG u y (k + 1) E) (clG u y (k + 1) E)

theorem shift_range (k i : Nat) (E : Edges) (h : i < k + 1 + E.length) : i < k + (E.length + 1) := by
  have t : k + 1 + E.length = k + (E.length + 1) := by rw [Nat.add_right_comm, Nat.add_assoc]
  rw [t] at h
  exact h

theorem k_range (k : Nat) (E : Edges) : k < k + (E.length + 1) :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) k)

theorem clG_false (a y : Nat -> Bool) (u : Nat) : forall (E : Edges) (k : Nat),
    (forall i, k <= i -> i < k + E.length -> a i = y i) -> evalClause a (clG u y k E) = false
  | [], _, _ => rfl
  | e :: E, k, h => by
    have ih := clG_false a y u E (k + 1) (fun i h1 h2 => h i (Nat.le_of_succ_le h1) (shift_range k i E h2))
    show evalClause a (cond (incB u e) ((!(y k), k) :: clG u y (k + 1) E) (clG u y (k + 1) E)) = false
    cases incB u e with
    | false => exact ih
    | true =>
      have hk : a k = y k := h k (Nat.le_refl k) (k_range k E)
      show (evalLit a (!(y k), k) || evalClause a (clG u y (k + 1) E)) = false
      rw [ih]
      cases ey : y k with
      | false =>
        show (a k || false) = false
        rw [hk, ey]
        rfl
      | true =>
        show (!(a k) || false) = false
        rw [hk, ey]
        rfl

theorem clG_par (a y : Nat -> Bool) (u : Nat) : forall (E : Edges) (k : Nat),
    evalClause a (clG u y k E) = false -> parL a u k E = parL y u k E
  | [], _, _ => rfl
  | e :: E, k, h => by
    have h' : evalClause a (cond (incB u e) ((!(y k), k) :: clG u y (k + 1) E) (clG u y (k + 1) E)) = false := h
    show bx (a k && incB u e) (parL a u (k + 1) E) = bx (y k && incB u e) (parL y u (k + 1) E)
    cases hi : incB u e with
    | false =>
      rw [hi] at h'
      rw [and_f, and_f, clG_par a y u E (k + 1) h']
    | true =>
      rw [hi] at h'
      have h2 : (evalLit a (!(y k), k) || evalClause a (clG u y (k + 1) E)) = false := h'
      cases el : evalLit a (!(y k), k) with
      | true => rw [el] at h2; exact Bool.noConfusion h2
      | false =>
        rw [el] at h2
        have hk : a k = y k := by
          cases ey : y k with
          | false =>
            have el' : a k = false := by rw [ey] at el; exact el
            exact el'
          | true =>
            have el' : (!(a k)) = false := by rw [ey] at el; exact el
            cases ea : a k with
            | false => rw [ea] at el'; exact Bool.noConfusion el'
            | true => rfl
        rw [hk, clG_par a y u E (k + 1) h2]

section
variable (E : Edges) (chi : Nat -> Bool)

def blockY (u : Nat) : List (List Bool) -> CNF
  | [] => []
  | y :: Y => cond (viol E chi (asg y) u) (clG u (asg y) 0 E :: blockY u Y) (blockY u Y)

/-- The Tseitin formula on the vertices below m. -/
def ts : Nat -> CNF
  | 0 => []
  | m + 1 => ts m ++ blockY E chi m (allBits E.length)

theorem block_ax (u : Nat) (C : Clause) : forall Y, memC C (blockY E chi u Y) = true ->
    forall a : Nat -> Bool, viol E chi a u = false -> evalClause a C = true
  | [], h, _, _ => Bool.noConfusion h
  | y :: Y, h, a, ha => by
    have h' : memC C (cond (viol E chi (asg y) u) (clG u (asg y) 0 E :: blockY E chi u Y) (blockY E chi u Y)) = true := h
    cases ev : viol E chi (asg y) u with
    | false => rw [ev] at h'; exact block_ax u C Y h' a ha
    | true =>
      rw [ev] at h'
      have h2 : (Found.Pnp62.beqCl (clG u (asg y) 0 E) C || memC C (blockY E chi u Y)) = true := h'
      cases eb : Found.Pnp62.beqCl (clG u (asg y) 0 E) C with
      | false => rw [eb] at h2; exact block_ax u C Y h2 a ha
      | true =>
        rw [← beqCl_eq _ _ eb]
        cases ec : evalClause a (clG u (asg y) 0 E) with
        | true => rfl
        | false =>
          have hp := clG_par a (asg y) u E 0 ec
          have t : viol E chi a u = viol E chi (asg y) u := by
            show bx (parL a u 0 E) (chi u) = bx (parL (asg y) u 0 E) (chi u)
            rw [hp]
          rw [ha, ev] at t
          exact Bool.noConfusion t

theorem ts_ax : forall (m : Nat) (C : Clause), memC C (ts E chi m) = true -> Exists fun u => u < m /\
    forall a : Nat -> Bool, viol E chi a u = false -> evalClause a C = true
  | 0, _, h => Bool.noConfusion h
  | m + 1, C, h => by
    cases Found.Pnp66.memC_app C _ (ts E chi m) h with
    | inl h1 =>
      cases ts_ax m C h1 with
      | intro u hu => exact Exists.intro u (And.intro (Nat.lt_succ_of_lt hu.1) hu.2)
    | inr h2 => exact Exists.intro m (And.intro (Nat.lt_succ_self m) (block_ax E chi m C _ h2))

theorem cnf_app (a : Nat -> Bool) (B : CNF) : forall A : CNF, evalCNF a (A ++ B) = true ->
    evalCNF a A = true /\ evalCNF a B = true
  | [], h => And.intro rfl h
  | c :: A, h => by
    have h' : (evalClause a c && evalCNF a (A ++ B)) = true := h
    cases ec : evalClause a c with
    | false => rw [ec] at h'; exact Bool.noConfusion h'
    | true =>
      rw [ec] at h'
      have t := cnf_app a B A h'
      exact And.intro (by show (evalClause a c && evalCNF a A) = true; rw [ec, t.1]; rfl) t.2

theorem block_sat (a : Nat -> Bool) (u : Nat) : forall Y, evalCNF a (blockY E chi u Y) = true ->
    forall y, InL y Y -> viol E chi (asg y) u = true -> evalClause a (clG u (asg y) 0 E) = true
  | [], _, _, hy, _ => nomatch hy
  | z :: Y, h, y, hy, hv => by
    have h' : evalCNF a (cond (viol E chi (asg z) u) (clG u (asg z) 0 E :: blockY E chi u Y) (blockY E chi u Y)) = true := h
    cases ez : viol E chi (asg z) u with
    | false =>
      rw [ez] at h'
      cases hy with
      | inl e => rw [e, ez] at hv; exact Bool.noConfusion hv
      | inr t => exact block_sat a u Y h' y t hv
    | true =>
      rw [ez] at h'
      have h2 : (evalClause a (clG u (asg z) 0 E) && evalCNF a (blockY E chi u Y)) = true := h'
      cases ec : evalClause a (clG u (asg z) 0 E) with
      | false => rw [ec] at h2; exact Bool.noConfusion h2
      | true =>
        rw [ec] at h2
        cases hy with
        | inl e => rw [e]; exact ec
        | inr t => exact block_sat a u Y h2 y t hv

theorem block_viol (a : Nat -> Bool) (u : Nat) (h : evalCNF a (blockY E chi u (allBits E.length)) = true) :
    viol E chi a u = false := by
  cases ev : viol E chi a u with
  | false => rfl
  | true =>
    let y := read a 0 E.length
    have hy : InL y (allBits E.length) := by
      have t0 := allBits_complete y
      rw [len_read] at t0
      exact t0
    have hv : viol E chi (asg y) u = true := by rw [viol_read]; exact ev
    have t := block_sat E chi a u _ h y hy hv
    rw [clG_false a (asg y) u E 0 (fun i _ hi => (asg_read a E.length i (by rw [Nat.zero_add] at hi; exact hi)).symm)] at t
    exact Bool.noConfusion t

theorem ts_sat (a : Nat -> Bool) : forall m, evalCNF a (ts E chi m) = true -> forall u, u < m -> viol E chi a u = false
  | 0, _, u, hu => absurd hu (Nat.not_lt_zero u)
  | m + 1, h, u, hu => by
    have t := cnf_app a _ (ts E chi m) h
    cases Found.Pnp115.lt_succ_cases hu with
    | inl lt => exact ts_sat a m t.1 u lt
    | inr e => rw [e]; exact block_viol E chi a m t.2

/-- With odd total charge the Tseitin formula is unsatisfiable. -/
theorem ts_unsat (m : Nat) (hl : NoLoop E) (hv : InV E m) (hodd : xorU chi m = true) (a : Nat -> Bool) :
    evalCNF a (ts E chi m) = false := by
  cases e : evalCNF a (ts E chi m) with
  | false => rfl
  | true => exact (unsat_odd E m hl hv chi hodd a (ts_sat E chi a m e)).elim

/-- The width lower bound for Tseitin formulas on expanding graphs. -/
theorem ts_width (m : Nat) (hl : NoLoop E) (hc : forall t, t < m -> Conn E m t) (hm : 2 <= m)
    (e : Nat) (hexp : Exp E m e) (p : RProof (ts E chi m) []) : e <= wd p :=
  width E chi m hl hc hm (ts E chi m) (ts_ax E chi m) e hexp p

end

end Found.Pnp197

#print axioms Found.Pnp197.and_f
#print axioms Found.Pnp197.shift_range
#print axioms Found.Pnp197.k_range
#print axioms Found.Pnp197.clG_false
#print axioms Found.Pnp197.clG_par
#print axioms Found.Pnp197.block_ax
#print axioms Found.Pnp197.ts_ax
#print axioms Found.Pnp197.cnf_app
#print axioms Found.Pnp197.block_sat
#print axioms Found.Pnp197.block_viol
#print axioms Found.Pnp197.ts_sat
#print axioms Found.Pnp197.ts_unsat
#print axioms Found.Pnp197.ts_width
