/-
  T330 piece 199. found/Pnp199 -- the Tseitin bounds with expansion asked only of vertex sets
  inside the graph (no vertex from m on).

    * junk_free: a least set implying a clause has no vertex from m on (removing such a vertex
      keeps the implication);
    * ExpIn E m e: every set inside the graph with m <= 3|s| <= 2m has at least e crossing edges;
    * width_in, ts_width_in, ts_size_in: Pnp196--198 with ExpIn in place of Exp.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp198

namespace Found.Pnp199

open Found.RootComp (Lit Clause CNF evalClause)
open Found.Pnp62 (memC RProof)
open Found.Pnp177 (wd)
open Found.Pnp100 (dd)
open Found.Pnp93 (nodes)
open Found.Pnp186 (bsw_general)
open Found.Pnp191 (asg)
open Found.Pnp189 (Edges NoLoop)
open Found.Pnp190 (viol Conn)
open Found.Pnp194 (allU_of satB impB sat_viol imp_use imp_of sz)
open Found.Pnp195 (nil_big medium)
open Found.Pnp196 (del asg_del_ne sz_del_lt min_set bnd bnd_le le_three)
open Found.Pnp197 (ts ts_ax)
open Found.Pnp198 (degL ts_vars ts_wF)

section
variable (E : Edges) (chi : Nat -> Bool) (m : Nat)

theorem junk_free (s : List Bool) (D : Clause) (hs : impB E chi m s D = true)
    (hmin : forall s', sz s' < sz s -> impB E chi m s' D = false) (u : Nat) (hu : m <= u) :
    asg s u = false := by
  cases e : asg s u with
  | false => rfl
  | true =>
    have t : impB E chi m (del s u) D = true := imp_of E chi m _ D (fun x hx hsat =>
      imp_use E chi m s D hs x hx (allU_of _ m (fun v hv => by
        show (!(asg s v) || !(viol E chi (asg x) v)) = true
        cases es : asg s v with
        | false => rfl
        | true =>
          have hvu : Not (v = u) := fun q => Nat.lt_irrefl u (Nat.lt_of_lt_of_le (q ▸ hv) hu)
          rw [sat_viol E chi m (del s u) x hsat v hv (by rw [asg_del_ne s u v hvu]; exact es)]
          rfl)))
    rw [hmin _ (sz_del_lt s u e)] at t
    exact Bool.noConfusion t

/-- Expansion for sets inside the graph. -/
def ExpIn (e : Nat) : Prop :=
  forall s : List Bool, (forall u, m <= u -> asg s u = false) -> m <= 3 * sz s -> 3 * sz s <= 2 * m -> e <= bnd E s

theorem width_in (hl : NoLoop E) (hc : forall t, t < m -> Conn E m t) (hm : 2 <= m) (F : CNF)
    (hax : forall C, memC C F = true -> Exists fun u => u < m /\
      forall a : Nat -> Bool, viol E chi a u = false -> evalClause a C = true)
    (e : Nat) (hexp : ExpIn E m e) (p : RProof F []) : e <= wd p := by
  cases medium E chi m F hm hax [] p (fun s h => Nat.le_trans (nil_big E chi m hl hc s h) (le_three _)) with
  | intro D hD =>
    cases hD.2.1 with
    | intro s hs =>
      cases min_set E chi m D (sz s) s (Nat.le_refl _) hs.2 with
      | intro s0 h0 =>
        have big : m <= 3 * sz s0 := hD.2.2 s0 h0.1
        have small : 3 * sz s0 <= 2 * m := Nat.le_trans (Nat.mul_le_mul_left 3 h0.2.1) hs.1
        have jf := junk_free E chi m s0 D h0.1 h0.2.2
        exact Nat.le_trans (hexp s0 jf big small) (Nat.le_trans (bnd_le E chi m hl s0 D h0.1 h0.2.2) hD.1)

theorem ts_width_in (hl : NoLoop E) (hc : forall t, t < m -> Conn E m t) (hm : 2 <= m)
    (e : Nat) (hexp : ExpIn E m e) (p : RProof (ts E chi m) []) : e <= wd p :=
  width_in E chi m hl hc hm (ts E chi m) (ts_ax E chi m) e hexp p

theorem ts_size_in (d c b k : Nat) (hdc : d + c = E.length + E.length)
    (hdeg : forall u, u < m -> degL u E <= d) (hl : NoLoop E) (hc : forall t, t < m -> Conn E m t)
    (hm : 2 <= m) (hexp : ExpIn E m k) (hk : d + b + 1 <= k) (p : RProof (ts E chi m) []) :
    (E.length + E.length) ^ b <= (dd (nodes p)).length * c ^ b := by
  cases Nat.lt_or_ge ((dd (nodes p)).length * c ^ b) ((E.length + E.length) ^ b) with
  | inr t => exact t
  | inl t =>
    cases bsw_general E.length d c b hdc (ts E chi m) (ts_vars E chi m) (ts_wF E chi m d hdeg) p t with
    | intro q hq =>
      have u := ts_width_in E chi m hl hc hm k hexp q
      exact absurd (Nat.le_trans hk (Nat.le_trans u hq)) (Nat.not_succ_le_self _)

end

end Found.Pnp199

#print axioms Found.Pnp199.junk_free
#print axioms Found.Pnp199.width_in
#print axioms Found.Pnp199.ts_width_in
#print axioms Found.Pnp199.ts_size_in
