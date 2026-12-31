/-
  T330 piece 3227. found/Pnp3227 -- H67 route (i), MagU piece MU3c-28b-6r16b: the loop with a step-indexed invariant.
  cf_loopInv (Pnp3071) asks for an invariant closed under every step and bounded at every state, which no growing loop
  state has. Here the invariant carries the step index i and only has to be kept for i < jl z (iter_invT), which is all
  that cf_loop (Pnp3069) uses (cf_loopInvT).
    * idx_eq, iter_invT_aux, iter_invT, cf_loopInvT.
  CIC dependence: none.
-/
import found.Pnp3071
namespace Found.Pnp3227
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp23 (tr)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF)
open Found.Pnp3067 (stepR)
open Found.Pnp3069 (cf_loop)

theorem idx_eq (j k : Nat) : j + 1 + k = j + (k + 1) := by lib_nat
theorem idx_le (j k jl : Nat) (h : j + (k + 1) <= jl) : j + 1 + k <= jl := (idx_eq j k) ▸ h
theorem idx_lt (j k jl : Nat) (h : j + (k + 1) <= jl) : j < jl :=
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (Nat.le_add_right (j + 1) k)) (idx_le j k jl h)
theorem zero_add' (i : Nat) : 0 + i = i := by lib_nat

theorem iter_invT_aux (g : List Bool -> List Bool) (jl : Nat) (I : Nat -> List Bool -> Prop)
    (hI : forall i s, i < jl -> I i s -> I (i + 1) (g s)) :
    forall (k j : Nat) (x : List Bool), j + k <= jl -> I j x -> I (j + k) (iterL g k x)
  | 0, _, _, _, h => h
  | k + 1, j, x, hk, h => by
    have r := iter_invT_aux g jl I hI k (j + 1) (g x) (idx_le j k jl hk) (hI j x (idx_lt j k jl hk) h)
    rw [idx_eq] at r
    exact r

/-- **a step-indexed invariant holds along the trajectory up to jl.** -/
theorem iter_invT (g : List Bool -> List Bool) (jl : Nat) (I : Nat -> List Bool -> Prop)
    (hI : forall i s, i < jl -> I i s -> I (i + 1) (g s)) (x : List Bool) (h0 : I 0 x) (i : Nat) (hi : i <= jl) :
    I i (iterL g i x) := by
  have r := iter_invT_aux g jl I hI i 0 x ((zero_add' i).symm ▸ hi) h0
  rw [zero_add'] at r
  exact r

/-- **the loop is one program under a step-indexed invariant.** -/
theorem cf_loopInvT (R S : List Bool -> Prop) (F x0 jf : List Bool -> List Bool) (jl : List Bool -> Nat)
    (cF : CompF S F) (cx : CompF R x0) (cj : CompF R jf) (hjn : forall z, R z -> jf z = tr (jl z)) (B : PE)
    (Inv : List Bool -> Nat -> List Bool -> Prop)
    (h0 : forall z, R z -> Inv z 0 (x0 z))
    (hs : forall z, R z -> forall i s, i < jl z -> Inv z i s -> Inv z (i + 1) (stepR F s))
    (hb : forall z, R z -> forall i s, i < jl z -> Inv z i s -> S s /\ s.length <= pe B z.length) :
    CompF R (fun z => iterL (stepR F) (jl z) (x0 z)) :=
  cf_loop R S F x0 jf jl cF cx cj hjn B
    (fun z hz i hi => hb z hz i _ hi (iter_invT (stepR F) (jl z) (Inv z) (hs z hz) (x0 z) (h0 z hz) i (Nat.le_of_lt hi)))

end Found.Pnp3227

#print axioms Found.Pnp3227.idx_eq
#print axioms Found.Pnp3227.idx_le
#print axioms Found.Pnp3227.idx_lt
#print axioms Found.Pnp3227.zero_add'
#print axioms Found.Pnp3227.iter_invT_aux
#print axioms Found.Pnp3227.iter_invT
#print axioms Found.Pnp3227.cf_loopInvT
