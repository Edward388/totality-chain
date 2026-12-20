/-
  T330 piece 1997. found/Pnp1997 -- the cover from correct keys below the block (route (a)-2, concrete
  checker H10 step (iv), PNP_MAP note 91 progress 682): cov_jf (Pnp1892) asks that the key value jf i of
  every cone item equal its node minus one. For the cover of block v only the predecessors of v are
  looked up, and they are below v, so it is enough that the items with node below v have the right key
  (cov_jfB): the item of the goal block itself (node v, whose table facts the checker step concludes)
  may carry any key. This keeps the honest construction free of the table facts of the goal node.

  cov_jfB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1889
import found.Pnp2082

namespace Found.Pnp1997

set_option autoImplicit false

open Found.Pnp1279 (lk CovW)

open Found.Pnp2081 (cX)
open Found.Pnp1726 (nthN)
open Found.Pnp1731 (predL)
open Found.Pnp1466 (wOf)

theorem cov_jfB (pr : Nat -> List Nat) (J : Nat -> Bool) (jt : Nat)
    (hpr : forall j i, i ∈ pr j -> i < j) (h0 : J 0 = true)
    {α : Type} (jf : Nat -> Nat) (val : Nat -> α) (pr2 : Nat -> List Nat) (v : Nat) (hv : v ∈ cX pr J jt \/ v = jt)
    (hsub : forall u, u ∈ pr2 v -> u ∈ pr v)
    (hjf : forall i, i < (predL (cX pr J jt)).length -> nthN (predL (cX pr J jt)) i + 1 < v ->
      jf i = nthN (predL (cX pr J jt)) i) :
    CovW pr2 J (wOf (fun i => jf i + 1) val (predL (cX pr J jt)).length) v := by
  intro u hu hJ
  have hu' := hsub u hu
  have hc : J u = true \/ u ∈ cX pr J jt := by
    cases hv with
    | inl a => exact Found.Pnp2081.cX_closed pr J jt hpr v a u hu'
    | inr a => rw [a] at hu'; exact Found.Pnp2081.cX_root pr J jt hpr u hu'
  cases hc with
  | inl h => rw [hJ] at h; exact Bool.noConfusion h
  | inr hm =>
    obtain ⟨i, hi, he⟩ := Found.Pnp1732.idx_of_mem u (cX pr J jt) hm
    have hi' : i < (predL (cX pr J jt)).length := by rw [Found.Pnp1731.len_predL]; exact hi
    have hn := (Found.Pnp2082.nth_cX pr J jt hpr h0 i hi').1
    have hlt : nthN (predL (cX pr J jt)) i + 1 < v := by rw [hn, he]; exact hpr v u hu'
    exact Found.Pnp1466.lk_wOf (fun i => jf i + 1) val u _ ⟨i, hi', by
      show jf i + 1 = u
      rw [hjf i hi' hlt]
      exact hn.trans he⟩

end Found.Pnp1997

#print axioms Found.Pnp1997.cov_jfB
