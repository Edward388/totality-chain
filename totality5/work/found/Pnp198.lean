/-
  T330 piece 198. found/Pnp198 -- the size lower bound for Tseitin formulas from the width
  bound (Pnp197) and the general Ben-Sasson--Wigderson relation (Pnp186).

    * degL u E: the number of edges at u; len_clG: every clause of the block of u has length
      degL u E; vars_clG: its variables are edge indices;
    * ts_form: every clause of ts is clG u (asg y) 0 E for some u < m;
    * ts_wF: with all degrees at most d, the initial width is at most d; ts_vars: the variables
      are below |E|;
    * ts_size: with expansion Exp E m k and d + b + 1 <= k, every resolution refutation of ts
      with S distinct clauses has (2|E|)^b <= S c^b, where d + c = 2|E|.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp197

namespace Found.Pnp198

open Found.RootComp (Lit Clause CNF)
open Found.Pnp62 (memC memL beqCl RProof beqCl_eq beqLit beqLit_eq)
open Found.Pnp65 (bv)
open Found.Pnp177 (wd wF mx mx_le)
open Found.Pnp100 (dd)
open Found.Pnp93 (nodes)
open Found.Pnp184 (VarsB)
open Found.Pnp186 (bsw_general)
open Found.Pnp191 (asg)
open Found.Pnp189 (Edges NoLoop incB)
open Found.Pnp190 (viol Conn)
open Found.Pnp196 (Exp)
open Found.Pnp197 (clG blockY ts ts_width shift_range k_range)

def degL (u : Nat) : Edges -> Nat
  | [] => 0
  | e :: E => bv (incB u e) + degL u E

theorem len_clG (u : Nat) (y : Nat -> Bool) : forall (E : Edges) (k : Nat), (clG u y k E).length = degL u E
  | [], _ => rfl
  | e :: E, k => by
    show (cond (incB u e) ((!(y k), k) :: clG u y (k + 1) E) (clG u y (k + 1) E)).length = bv (incB u e) + degL u E
    cases incB u e with
    | false =>
      show (clG u y (k + 1) E).length = 0 + degL u E
      rw [len_clG u y E (k + 1), Nat.zero_add]
    | true =>
      show (clG u y (k + 1) E).length + 1 = 1 + degL u E
      rw [len_clG u y E (k + 1), Nat.add_comm]

theorem vars_clG (u : Nat) (y : Nat -> Bool) (l : Lit) : forall (E : Edges) (k : Nat),
    memL l (clG u y k E) = true -> l.2 < k + E.length
  | [], _, h => Bool.noConfusion h
  | e :: E, k, h => by
    have h' : memL l (cond (incB u e) ((!(y k), k) :: clG u y (k + 1) E) (clG u y (k + 1) E)) = true := h
    cases hi : incB u e with
    | false =>
      rw [hi] at h'
      exact shift_range k l.2 E (vars_clG u y l E (k + 1) h')
    | true =>
      rw [hi] at h'
      have h2 : (beqLit (!(y k), k) l || memL l (clG u y (k + 1) E)) = true := h'
      cases eb : beqLit (!(y k), k) l with
      | true =>
        rw [← beqLit_eq _ _ eb]
        exact k_range k E
      | false =>
        rw [eb] at h2
        exact shift_range k l.2 E (vars_clG u y l E (k + 1) h2)

theorem memC_cons (C D : Clause) (F : CNF) (h : memC D F = true) : memC D (C :: F) = true := by
  show (beqCl C D || memC D F) = true
  rw [h]
  cases beqCl C D <;> rfl

theorem wF_of (d : Nat) : forall F : CNF, (forall C, memC C F = true -> C.length <= d) -> wF F <= d
  | [], _ => Nat.zero_le d
  | C :: F, h => mx_le _ _ d (h C (by
      show (beqCl C C || memC C F) = true
      rw [Found.Pnp66.beqCl_refl]
      rfl)) (wF_of d F (fun D hD => h D (memC_cons C D F hD)))

section
variable (E : Edges) (chi : Nat -> Bool)

theorem block_form (u : Nat) (C : Clause) : forall Y, memC C (blockY E chi u Y) = true ->
    Exists fun y : List Bool => C = clG u (asg y) 0 E
  | [], h => Bool.noConfusion h
  | y :: Y, h => by
    have h' : memC C (cond (viol E chi (asg y) u) (clG u (asg y) 0 E :: blockY E chi u Y) (blockY E chi u Y)) = true := h
    cases ev : viol E chi (asg y) u with
    | false => rw [ev] at h'; exact block_form u C Y h'
    | true =>
      rw [ev] at h'
      have h2 : (beqCl (clG u (asg y) 0 E) C || memC C (blockY E chi u Y)) = true := h'
      cases eb : beqCl (clG u (asg y) 0 E) C with
      | true => exact Exists.intro y (beqCl_eq _ _ eb).symm
      | false => rw [eb] at h2; exact block_form u C Y h2

theorem ts_form : forall (m : Nat) (C : Clause), memC C (ts E chi m) = true ->
    Exists fun u => u < m /\ Exists fun y : List Bool => C = clG u (asg y) 0 E
  | 0, _, h => Bool.noConfusion h
  | m + 1, C, h => by
    cases Found.Pnp66.memC_app C _ (ts E chi m) h with
    | inl h1 =>
      cases ts_form m C h1 with
      | intro u hu => exact Exists.intro u (And.intro (Nat.lt_succ_of_lt hu.1) hu.2)
    | inr h2 => exact Exists.intro m (And.intro (Nat.lt_succ_self m) (block_form E chi m C _ h2))

theorem ts_wF (m d : Nat) (hdeg : forall u, u < m -> degL u E <= d) : wF (ts E chi m) <= d :=
  wF_of d _ (fun C hC => by
    cases ts_form E chi m C hC with
    | intro u hu =>
      cases hu.2 with
      | intro y hy =>
        rw [hy, len_clG]
        exact hdeg u hu.1)

theorem ts_vars (m : Nat) : VarsB E.length (ts E chi m) := fun C hC l hl => by
  cases ts_form E chi m C hC with
  | intro u hu =>
    cases hu.2 with
    | intro y hy =>
      rw [hy] at hl
      have t := vars_clG u (asg y) l E 0 hl
      rw [Nat.zero_add] at t
      exact t

/-- The size lower bound for Tseitin formulas on expanding graphs of degree at most d. -/
theorem ts_size (m d c b k : Nat) (hdc : d + c = E.length + E.length)
    (hdeg : forall u, u < m -> degL u E <= d) (hl : NoLoop E) (hc : forall t, t < m -> Conn E m t)
    (hm : 2 <= m) (hexp : Exp E m k) (hk : d + b + 1 <= k) (p : RProof (ts E chi m) []) :
    (E.length + E.length) ^ b <= (dd (nodes p)).length * c ^ b := by
  cases Nat.lt_or_ge ((dd (nodes p)).length * c ^ b) ((E.length + E.length) ^ b) with
  | inr t => exact t
  | inl t =>
    cases bsw_general E.length d c b hdc (ts E chi m) (ts_vars E chi m) (ts_wF E chi m d hdeg) p t with
    | intro q hq =>
      have u := ts_width E chi m hl hc hm k hexp q
      exact absurd (Nat.le_trans hk (Nat.le_trans u hq)) (Nat.not_succ_le_self _)

end

end Found.Pnp198

#print axioms Found.Pnp198.len_clG
#print axioms Found.Pnp198.vars_clG
#print axioms Found.Pnp198.memC_cons
#print axioms Found.Pnp198.wF_of
#print axioms Found.Pnp198.block_form
#print axioms Found.Pnp198.ts_form
#print axioms Found.Pnp198.ts_wF
#print axioms Found.Pnp198.ts_vars
#print axioms Found.Pnp198.ts_size
