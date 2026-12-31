/-
  T330 piece 3656. found/Pnp3656 -- chain 3, step c5d-15j: the front term's value bound under one size bound Z.
  cf_frontT (Pnp3252) proves VB (WF (Mz |z|)) frontT r at the input code length |z|. The same argument works at any
  bound Z on the code of the environment: if the codes of r, env8 r and envF q r, the table size |E'|^n' and its
  square power are at most Z, frontT has value bound WF (Mz Z) (vb_frontZ). This is the form the per-layer hypothesis
  of vb_vecsQ (Pnp3653) needs, with Z a bound over all layers.
    * vb_frontZ.
  Lean 4 core only, proofs by hand, no axioms.
-/
import found.Pnp3252
namespace Found.Pnp3656
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3005 (allB)
open Found.Pnp3215 (Mz n_le_Mz add_le_Mz sq_le_Mz aqq_le_Mz lt_Mz dbl1_le_Mz)
open Found.Pnp3225 (g2)
open Found.Pnp3240 (GI hvF env8 envF frontT)
open Found.Pnp3251 (WF vb_frontT)
open Found.Pnp3252 (bndI_nat bndI_list)

/-- **the front term's value bound under one size bound Z.** -/
theorem vb_frontZ (Z q g0 : Nat) (g : List Nat) (r : Env GI) (hZ : (cV (envCode r)).length <= Z)
    (hg : (hvF r).2 = g0 :: g) (hp : r.get (.s .z) = q + 1) (hn' : r.get (.s (.s .z)) = g.length + 1)
    (hgB : allB q (g0 :: g)) (hEB : allB q (r.get .z)) (hE1 : 1 <= (r.get .z).length)
    (hEK : Nat.le (Nat.pow (r.get .z).length (r.get (.s (.s .z)))) Z)
    (hX1 : 1 <= Nat.pow (r.get .z).length (r.get (.s (.s .z))))
    (hK : Nat.le (Nat.pow (Nat.mul (Nat.pow (r.get .z).length (r.get (.s (.s .z)))) (Nat.pow (r.get .z).length (r.get (.s (.s .z)))))
      (r.get (.s (.s (.s (.s (.s .z))))))) Z)
    (hc8 : (cV (envCode (env8 r))).length <= Z) (hcF : (cV (envCode (envF q r))).length <= Z) :
    VB (WF (Mz Z)) frontT r := by
  have hq : q + 1 <= Z := Nat.le_trans (hp ▸ bndI_nat r (.s .z)) hZ
  have hq' : q <= Z := Nat.le_trans (Nat.le_succ q) hq
  have hgl : g.length + 1 <= Z := Nat.le_trans (hn' ▸ bndI_nat r (.s (.s .z))) hZ
  exact vb_frontT q g0 (Mz Z) g r (n_le_Mz _ _ hZ) (n_le_Mz _ _ hc8)
    (n_le_Mz _ _ hcF) hg hp hn' (aqq_le_Mz _ q hq') (add_le_Mz _ q q hq' hq') (lt_Mz _ _ hq) (n_le_Mz _ _ hgl)
    (dbl1_le_Mz _ _ hgl) (Nat.le_trans (g2 _) (dbl1_le_Mz _ _ hgl)) hEB hE1
    (n_le_Mz _ _ (Nat.le_trans (bndI_list r .z) hZ))
    (n_le_Mz _ _ hEK) hX1 (sq_le_Mz _ _ hEK) (n_le_Mz _ _ hK)
    (n_le_Mz _ _ (Nat.le_trans (bndI_nat r _) hZ)) (n_le_Mz _ _ (Nat.le_trans (bndI_nat r _) hZ)) hgB

end Found.Pnp3656

#print axioms Found.Pnp3656.vb_frontZ
