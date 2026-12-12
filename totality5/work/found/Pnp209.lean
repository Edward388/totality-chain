/-
  T330 piece 209. found/Pnp209 -- tree-like resolution refutations of hypercube Tseitin
  formulas have size 2^{Omega(2^d)}.

    * q_tree: if 2d + K + 1 <= k and 3k <= 2^d, every tree-like resolution refutation of the
      Tseitin formula of Q_d has more than 2^K nodes (Ben-Sasson--Wigderson tree form, Pnp181,
      with the width bound Pnp199.ts_width_in and the expansion Pnp207.q_exp).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp208

namespace Found.Pnp209

open Found.Pnp62 (RProof)
open Found.Pnp177 (wd wF)
open Found.Pnp181 (pw2 bsw_tree)
open Found.Pnp197 (ts)
open Found.Pnp204 (p2 Q)

theorem q_tree (chi : Nat -> Bool) (d K k : Nat) (hd : 1 <= d) (hk : 2 * d + K + 1 <= k) (h3 : 3 * k <= p2 d)
    (p : RProof (ts (Q d) chi (p2 d)) []) : Not (p.size <= pw2 K) := by
  intro hs
  have hm : 2 <= p2 d := by
    cases d with
    | zero => exact absurd hd (Nat.not_succ_le_zero 0)
    | succ d' =>
      show 2 <= p2 d' + p2 d'
      exact Nat.add_le_add (Found.Pnp205.p2_pos d') (Found.Pnp205.p2_pos d')
  have hw : wF (ts (Q d) chi (p2 d)) <= 2 * d :=
    Found.Pnp198.ts_wF (Q d) chi (p2 d) (2 * d) (fun u _ => Found.Pnp205.deg_q d u)
  cases bsw_tree _ K p hs with
  | intro q hq =>
    have lo := Found.Pnp199.ts_width_in (Q d) chi (p2 d) (Found.Pnp205.q_noloop d)
      (fun t ht => Found.Pnp206.q_conn d t ht) hm k (Found.Pnp207.q_exp d k h3) q
    have t : k <= 2 * d + K := Nat.le_trans lo (Nat.le_trans hq (Nat.add_le_add_right hw K))
    exact absurd (Nat.le_trans hk t) (Nat.not_succ_le_self _)

end Found.Pnp209

#print axioms Found.Pnp209.q_tree
