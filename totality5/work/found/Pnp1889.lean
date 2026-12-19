/-
  T330 piece 1889. found/Pnp1889 -- the cone items cover the predecessors of every cone node (route
  (a)-2, PNP_MAP note 91 progress 552, completeness step H9d1e25-9e): the honest witness of goal block
  jt lists one item per node of the cone list coneL pr J jt, the item of index i sitting at node
  nthN (predL cone) i + 1 (Pnp1731, Pnp1732), and its witness list is wOf of these nodes (Pnp1466). The
  cone is closed (cone_closed, Pnp1730): every predecessor under pr of a cone node is on J or in the
  cone. So for every list P of nodes inside pr v of a cone node v, each member off J is found in the
  witness list (cone_lk); this gives both the cover CovW of any predecessor family inside pr (cov_cone)
  and the cover form of the true predecessors that cfQ_eqvR (Pnp1888) asks (cov_coneH).

  cone_lk, cov_cone, cov_coneH.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1732
import found.Pnp1466

namespace Found.Pnp1889

set_option autoImplicit false

open Found.Pnp1279 (lk CovW)
open Found.Pnp1281 (coneL)
open Found.Pnp1726 (nthN)
open Found.Pnp1731 (predL)
open Found.Pnp1466 (wOf)

section
variable (pr : Nat -> List Nat) (J : Nat -> Bool) (jt : Nat)
  (hpr : forall j i, i ∈ pr j -> i < j) (hj : J jt = false) (h0 : J 0 = true)
include hpr hj h0

theorem cone_lk {α : Type} (val : Nat -> α) (v : Nat) (hv : v ∈ coneL pr J jt) (u : Nat) (hu : u ∈ pr v)
    (hJ : J u = false) :
    Exists fun a => lk (wOf (fun i => nthN (predL (coneL pr J jt)) i + 1) val (predL (coneL pr J jt)).length) u = some a := by
  have hc := ((Found.Pnp1730.cone_closed pr J jt hpr hj v hv).2 u hu)
  cases hc with
  | inl h => rw [hJ] at h; exact Bool.noConfusion h
  | inr hm =>
    obtain ⟨i, hi, he⟩ := Found.Pnp1732.idx_of_mem u (coneL pr J jt) hm
    have hi' : i < (predL (coneL pr J jt)).length := by rw [Found.Pnp1731.len_predL]; exact hi
    have hn := (Found.Pnp1732.nth_cone pr J jt hpr hj h0 i hi').1
    exact Found.Pnp1466.lk_wOf _ val u _ ⟨i, hi', hn.trans he⟩

theorem cov_cone {α : Type} (val : Nat -> α) (pr2 : Nat -> List Nat) (v : Nat) (hv : v ∈ coneL pr J jt)
    (hsub : forall u, u ∈ pr2 v -> u ∈ pr v) :
    CovW pr2 J (wOf (fun i => nthN (predL (coneL pr J jt)) i + 1) val (predL (coneL pr J jt)).length) v :=
  fun u hu hJ => cone_lk pr J jt hpr hj h0 val v hv u (hsub u hu) hJ

theorem cov_coneH {α : Type} (val : Nat -> α) (P : List Nat) (v : Nat) (hv : v ∈ coneL pr J jt)
    (hsub : forall u, u ∈ P -> u ∈ pr v) :
    forall u, u ∈ P -> J u = true \/
      Exists fun a => lk (wOf (fun i => nthN (predL (coneL pr J jt)) i + 1) val (predL (coneL pr J jt)).length) u = some a := by
  intro u hu
  cases hJ : J u with
  | true => exact Or.inl rfl
  | false => exact Or.inr (cone_lk pr J jt hpr hj h0 val v hv u (hsub u hu) hJ)

end

end Found.Pnp1889

#print axioms Found.Pnp1889.cone_lk
#print axioms Found.Pnp1889.cov_cone
#print axioms Found.Pnp1889.cov_coneH
