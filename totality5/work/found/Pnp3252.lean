/-
  T330 piece 3252. found/Pnp3252 -- chain 3, step C3-7 s4 (TLA9f-18s-11): the front term as one register program. On
  inputs z = code of an input environment r with the size conditions RSF (the found seed g0 :: g of length n', the
  table size |E'|^n' and its square power at most |z|, the codes of env8 r and envF q r at most |z|), frontT has
  bounded values at the polynomial width WFPE PM (vb_frontT of Pnp3251 at X = Mz |z|), so it is one register program
  (cf_frontT, via cf_of_VB Pnp3047).
    * bndI_nat, bndI_list, WFPE, pe_WF, RSF, cf_frontT.
  CIC dependence: none.
-/
import found.Pnp3251
namespace Found.Pnp3252
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3 (PE pe)
open Found.Owf219 (CompF cf_id)
open Found.Pnp3001 (VB)
open Found.Pnp3005 (allB)
open Found.Pnp3047 (cf_of_VB)
open Found.Pnp3209 (m6 a3 eL eS)
open Found.Pnp3212 (var_le)
open Found.Pnp3214 (decE decE_ok nat_le_code len_le_vc)
open Found.Pnp3215 (Mz PM pe_PM n_le_Mz add_le_Mz sq_le_Mz aqq_le_Mz lt_Mz dbl1_le_Mz)
open Found.Pnp3218 (WTPE pe_WT)
open Found.Pnp3225 (g2)
open Found.Pnp3240 (GI hvF env8 envF frontT)
open Found.Pnp3251 (WF vb_frontT)

theorem bndI_nat (r : Env GI) (v : Var GI .nat) : Nat.le (r.get v) (cV (envCode r)).length :=
  Nat.le_trans (nat_le_code _) (var_le r v)

theorem bndI_list (r : Env GI) (v : Var GI (.list .nat)) : (r.get v).length <= (cV (envCode r)).length :=
  Nat.le_trans (len_le_vc _ _) (var_le r v)

/-- the width WF (Mz k) as a polynomial. -/
def WFPE (a : PE) : PE :=
  .add (WTPE a a a a a) (.add (a3 (.c 8) (.c 8) (a3 (eL a a) (eL a a) (m6 a))) (.add (a3 (.c 8) (.c 8) (eS a a)) (m6 a)))

theorem pe_WF (k : Nat) : pe (WFPE PM) k = WF (Mz k) := rfl

/-- the inputs: codes of a front environment with the size conditions. -/
def RSF (z : List Bool) : Prop :=
  Exists fun q : Nat => Exists fun g0 : Nat => Exists fun g : List Nat => Exists fun r : Env GI =>
    z = cV (envCode r) /\ (hvF r).2 = g0 :: g /\ r.get (.s .z) = q + 1 /\ r.get (.s (.s .z)) = g.length + 1 /\
    allB q (g0 :: g) /\ allB q (r.get .z) /\ 1 <= (r.get .z).length /\
    Nat.le (Nat.pow (r.get .z).length (r.get (.s (.s .z)))) z.length /\ 1 <= Nat.pow (r.get .z).length (r.get (.s (.s .z))) /\
    Nat.le (Nat.pow (Nat.mul (Nat.pow (r.get .z).length (r.get (.s (.s .z)))) (Nat.pow (r.get .z).length (r.get (.s (.s .z)))))
      (r.get (.s (.s (.s (.s (.s .z))))))) z.length /\
    (cV (envCode (env8 r))).length <= z.length /\ (cV (envCode (envF q r))).length <= z.length

/-- **the front term is one register program on RSF.** -/
theorem cf_frontT : CompF RSF (fun z => cV (vc (.list (.list (.list .nat))) (den frontT (decE GI z)))) := by
  refine cf_of_VB frontT RSF (fun z => z) (decE GI) (WFPE PM) .x (cf_id RSF) ?_ ?_ ?_
  · intro z hz
    have ⟨_, _, _, r, ez, _⟩ := hz
    subst ez
    rw [decE_ok]
  · intro z hz
    have ⟨q, g0, g, r, ez, hg, hp, hn', hgB, hEB, hE1, hEK, hX1, hK, hc8, hcF⟩ := hz
    subst ez
    rw [decE_ok, pe_WF]
    have hq : q + 1 <= (cV (envCode r)).length := hp ▸ bndI_nat r (.s .z)
    have hq' : q <= (cV (envCode r)).length := Nat.le_trans (Nat.le_succ q) hq
    have hgl : g.length + 1 <= (cV (envCode r)).length := hn' ▸ bndI_nat r (.s (.s .z))
    have hpw := hEK
    exact vb_frontT q g0 (Mz (cV (envCode r)).length) g r (n_le_Mz _ _ (Nat.le_refl _)) (n_le_Mz _ _ hc8)
      (n_le_Mz _ _ hcF) hg hp hn' (aqq_le_Mz _ q hq') (add_le_Mz _ q q hq' hq') (lt_Mz _ _ hq) (n_le_Mz _ _ hgl)
      (dbl1_le_Mz _ _ hgl) (Nat.le_trans (g2 _) (dbl1_le_Mz _ _ hgl)) hEB hE1 (n_le_Mz _ _ (bndI_list r .z))
      (n_le_Mz _ _ hpw) hX1 (sq_le_Mz _ _ hpw) (n_le_Mz _ _ hK) (n_le_Mz _ _ (bndI_nat r _)) (n_le_Mz _ _ (bndI_nat r _)) hgB
  · intro z hz
    have ⟨_, _, _, r, ez, _⟩ := hz
    subst ez
    rw [decE_ok]
    exact Nat.le_refl _

end Found.Pnp3252

#print axioms Found.Pnp3252.bndI_nat
#print axioms Found.Pnp3252.bndI_list
#print axioms Found.Pnp3252.pe_WF
#print axioms Found.Pnp3252.cf_frontT
