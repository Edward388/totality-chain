/-
  T330 piece 576. found/Pnp576 -- the IMP-style tree computes what its leaves compute, with every
  DNF small on every leaf (route W, algorithmic side: Pnp551.seqK_eval for Pnp572.seqQ).

  With fuel at least n (nfree_le: there are at most n free variables below n), the rounds on each
  DNF stop (Pnp575.procQ_eval), so for an assignment a consistent with rho the tree seqQ evaluates
  at a to what the leaf tree h evaluates at a on a region sigma extending rho, consistent with a,
  on which every DNF of the list has a canonical tree of height at most k (seqQ_eval).
    * nfree_le, seqQ_eval.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp575

namespace Found.Pnp576

open Found.Pnp329 (Cons)
open Found.Pnp335 (Ext ext_refl)
open Found.Pnp337 (Term DNF)
open Found.Pnp339 (DT evalDT vs)
open Found.Pnp423 (ext_trans)
open Found.Pnp551 (SmallL small_mono)
open Found.Pnp572 (seqQ)
open Found.Pnp574 (nfree fr_le)
open Found.Pnp575 (procQ_eval)

theorem nfree_le (rho : Nat -> Option Bool) : forall n, nfree rho n <= n
  | 0 => Nat.le_refl 0
  | n + 1 => Nat.add_le_add (nfree_le rho n) (fr_le (rho n))

theorem seqQ_eval (P : (Nat -> Bool) -> Bool) (h : (Nat -> Option Bool) -> DT) (k n fuel : Nat) (hfu : n <= fuel) :
    forall (Ds : List DNF) (rho : Nat -> Option Bool),
      (forall D, D ∈ Ds -> forall t, t ∈ D -> forall u, u ∈ vs t -> u < n) ->
      (forall sigma, Ext rho sigma -> SmallL k Ds sigma -> forall a, Cons a sigma -> evalDT a (h sigma) = P a) ->
      forall a, Cons a rho -> evalDT a (seqQ h k fuel Ds rho) = P a
  | [], rho, _, H, a, hc => H rho (ext_refl rho) True.intro a hc
  | D :: Ds, rho, hD, H, a, hc =>
    procQ_eval P k D n (hD D (List.Mem.head Ds)) (fun r => seqQ h k fuel Ds r) fuel rho
      (Nat.le_trans (nfree_le rho n) hfu)
      (fun sigma hs hsm a' ha' => seqQ_eval P h k n fuel hfu Ds sigma
        (fun D' hD' => hD D' (List.Mem.tail D hD'))
        (fun u hu hsl b hb => H u (ext_trans _ _ _ hs hu) ⟨small_mono k D sigma u hu hsm, hsl⟩ b hb) a' ha')
      a hc

end Found.Pnp576

#print axioms Found.Pnp576.nfree_le
#print axioms Found.Pnp576.seqQ_eval
