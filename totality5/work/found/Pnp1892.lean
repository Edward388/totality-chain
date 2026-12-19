/-
  T330 piece 1892. found/Pnp1892 -- the cover with the checker's witness nodes (route (a)-2, PNP_MAP
  note 91 progress 555, completeness step H9d1e25-9h): the checker rebuilds the witness list of the
  items from their predecessor fields, the node of item i being jf i + 1 with jf i the value its
  predecessor field holds. When every such field holds the cone node nthN (predL cone) i minus one
  (the honest witness), the two witness lists agree entry by entry, so they are equal (wOf_congr), and
  the cone cover (cov_cone, cov_coneH, Pnp1889) holds for the checker's witness list (cov_jf, covH_jf).

  wOf_congr, cov_jf, covH_jf.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1889

namespace Found.Pnp1892

set_option autoImplicit false

open Found.Pnp1279 (lk CovW)
open Found.Pnp1281 (coneL)
open Found.Pnp1726 (nthN)
open Found.Pnp1731 (predL)
open Found.Pnp1466 (wOf)

theorem wOf_congr {α : Type} (blk blk' : Nat -> Nat) (val val' : Nat -> α) :
    forall n, (forall i, i < n -> blk i = blk' i /\ val i = val' i) -> wOf blk val n = wOf blk' val' n
  | 0, _ => rfl
  | n + 1, h => by
    show wOf blk val n ++ [(blk n, val n)] = wOf blk' val' n ++ [(blk' n, val' n)]
    rw [wOf_congr blk blk' val val' n (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      (h n (Nat.lt_succ_self n)).1, (h n (Nat.lt_succ_self n)).2]

section
variable (pr : Nat -> List Nat) (J : Nat -> Bool) (jt : Nat)
  (hpr : forall j i, i ∈ pr j -> i < j) (hj : J jt = false) (h0 : J 0 = true)
include hpr hj h0

theorem cov_jf {α : Type} (jf : Nat -> Nat) (val : Nat -> α)
    (hjf : forall i, i < (predL (coneL pr J jt)).length -> jf i = nthN (predL (coneL pr J jt)) i)
    (pr2 : Nat -> List Nat) (v : Nat) (hv : v ∈ coneL pr J jt) (hsub : forall u, u ∈ pr2 v -> u ∈ pr v) :
    CovW pr2 J (wOf (fun i => jf i + 1) val (predL (coneL pr J jt)).length) v := by
  rw [wOf_congr (fun i => jf i + 1) (fun i => nthN (predL (coneL pr J jt)) i + 1) val val _
    (fun i hi => ⟨by rw [hjf i hi], rfl⟩)]
  exact Found.Pnp1889.cov_cone pr J jt hpr hj h0 val pr2 v hv hsub

theorem covH_jf {α : Type} (jf : Nat -> Nat) (val : Nat -> α)
    (hjf : forall i, i < (predL (coneL pr J jt)).length -> jf i = nthN (predL (coneL pr J jt)) i)
    (P : List Nat) (v : Nat) (hv : v ∈ coneL pr J jt) (hsub : forall u, u ∈ P -> u ∈ pr v) :
    forall u, u ∈ P -> J u = true \/
      Exists fun a => lk (wOf (fun i => jf i + 1) val (predL (coneL pr J jt)).length) u = some a := by
  rw [wOf_congr (fun i => jf i + 1) (fun i => nthN (predL (coneL pr J jt)) i + 1) val val _
    (fun i hi => ⟨by rw [hjf i hi], rfl⟩)]
  exact Found.Pnp1889.cov_coneH pr J jt hpr hj h0 val P v hv hsub

end

end Found.Pnp1892

#print axioms Found.Pnp1892.wOf_congr
#print axioms Found.Pnp1892.cov_jf
#print axioms Found.Pnp1892.covH_jf
