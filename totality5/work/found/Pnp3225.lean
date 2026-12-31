/-
  T330 piece 3225. found/Pnp3225 -- chain 3, step C3-7 s4 (TLA9f-18p-3): the seed table on its own element list as one
  register program. In the context GE = (ng, E', p, d, n', E, n, t) the term seedE is the seed table on the element list
  elsT E' ng p d n' (Pnp3220). On inputs that code a seed context with the size conditions RSE (sizes at most the input
  length), seedE satisfies the value bound at the polynomial width WTPE (Pnp3218), so it is one register program
  (cf_seedE, via cf_of_VB, Pnp3047), and its output is the code of window 4's seedN on the element list (seedE_out).
    * GE, seedE, RSE, bndE_nat, bndE_list, cf_seedE, seedE_out.
  CIC dependence: none.
-/
import found.Pnp3220
import found.Pnp3215
namespace Found.Pnp3225
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3 (PE pe)
open Found.Owf219 (CompF cf_id)
open Found.Pnp3001 (VB)
open Found.Pnp3005 (allB)
open Found.Pnp3047 (cf_of_VB)
open Found.Pnp3055 (mapMd)
open Found.Pnp3057 (mulL)
open Found.Pnp3148 (qvN)
open Found.Pnp3152 (seedT elsT)
open Found.Pnp3212 (var_le vb_var)
open Found.Pnp3214 (decE decE_ok nat_le_code len_le_vc)
open Found.Pnp3215 (Mz PM pe_PM n_le_Mz add_le_Mz sq_le_Mz aqq_le_Mz lt_Mz dbl1_le_Mz Mz_le_W)
open Found.Pnp3218 (WT WTPE pe_WT le_WT)
open LibAccFqRounds (mapL)
open LibAccQElems (vecs)

/-- the context: ng, E', p, d, n', E, n, t. -/
abbrev GE : List Ty := [.list .nat, .list .nat, .nat, .nat, .nat, .nat, .nat, .nat]

def seedE : Tm GE (.list (.list (.list .nat))) :=
  seedT (.var .z) (elsT (.var (.s .z)) (.var .z) (.var (.s (.s .z))) (.var (.s (.s (.s .z)))) (.var (.s (.s (.s (.s .z))))))
    (.var (.s (.s .z))) (.var (.s (.s (.s .z)))) (.var (.s (.s (.s (.s (.s .z)))))) (.var (.s (.s (.s (.s (.s (.s .z))))))) (.var (.s (.s (.s (.s (.s (.s (.s .z))))))))

/-- the inputs: codes of a seed context with the size conditions. -/
def RSE (z : List Bool) : Prop :=
  Exists fun q : Nat => Exists fun g0 : Nat => Exists fun g : List Nat => Exists fun r : Env GE =>
    z = cV (envCode r) /\ (r.get (.s (.s .z))) = q + 1 /\ (r.get .z) = mapMd (q + 1) (mulL q (g0 :: g)) /\
    (r.get (.s (.s (.s .z)))) = g.length + 1 /\ allB q (r.get (.s .z)) /\ 1 <= (r.get (.s .z)).length /\
    Nat.le (Nat.pow (r.get (.s .z)).length (r.get (.s (.s (.s (.s .z)))))) z.length /\ 1 <= Nat.pow (r.get (.s .z)).length (r.get (.s (.s (.s (.s .z))))) /\
    Nat.le (Nat.pow (Nat.mul (Nat.pow (r.get (.s .z)).length (r.get (.s (.s (.s (.s .z)))))) (Nat.pow (r.get (.s .z)).length (r.get (.s (.s (.s (.s .z))))))) (r.get (.s (.s (.s (.s (.s (.s (.s .z))))))))) z.length /\
    g.length + 1 <= z.length

theorem bndE_nat (r : Env GE) (v : Var GE .nat) : Nat.le (r.get v) (cV (envCode r)).length :=
  Nat.le_trans (nat_le_code _) (var_le r v)

theorem bndE_list (r : Env GE) (v : Var GE (.list .nat)) : (r.get v).length <= (cV (envCode r)).length :=
  Nat.le_trans (len_le_vc _ _) (var_le r v)

theorem g2 (a : Nat) : a + 1 + 1 <= a + 1 + (a + 1) + 1 := Nat.add_le_add_right (Nat.le_add_left (a + 1) (a + 1)) 1

/-- **the seed table on its own element list as one register program.** -/
theorem cf_seedE : CompF RSE (fun z => cV (vc (.list (.list (.list .nat))) (den seedE (decE GE z)))) := by
  refine cf_of_VB seedE RSE (fun z => z) (decE GE) (WTPE PM PM PM PM PM) .x (cf_id RSE) ?_ ?_ ?_
  · intro z hz
    have ⟨_, _, _, r, ez, _⟩ := hz
    subst ez
    rw [decE_ok]
  · intro z hz
    have ⟨q, g0, g, r, ez, hp, hng, hd, hEB, hE1, hpw, hX1, hK, hg⟩ := hz
    subst ez
    rw [decE_ok, pe_WT, pe_PM]
    have hq : q + 1 <= (cV (envCode r)).length := hp ▸ bndE_nat r (.s (.s .z))
    have hq' : q <= (cV (envCode r)).length := Nat.le_trans (Nat.le_succ q) hq
    have hw : (cV (envCode r)).length <= WT (Mz (cV (envCode r)).length) (Mz (cV (envCode r)).length)
        (Mz (cV (envCode r)).length) (Mz (cV (envCode r)).length) (Mz (cV (envCode r)).length) :=
      le_WT (Nat.le_trans (n_le_Mz _ _ (Nat.le_refl _)) (Mz_le_W _ _ _ _ _))
    have hgB : allB q (den (.var .z : Tm GE (.list .nat)) r) := by
      show allB q (r.get .z)
      rw [hng]; exact Found.Pnp3169.allB_mapMd q _
    exact Found.Pnp3220.vb_seedEls q g0 _ _ _ _ _ g (Nat.le_refl _) (aqq_le_Mz _ q hq') (add_le_Mz _ q q hq' hq')
      (lt_Mz _ _ hq) (n_le_Mz _ _ hg) (Nat.le_trans (Nat.succ_le_succ (Nat.add_le_add hg hg)) (dbl1_le_Mz _ _ (Nat.le_refl _)))
      (n_le_Mz _ _ hg) (Nat.le_trans (g2 _) (Nat.le_trans (Nat.succ_le_succ (Nat.add_le_add hg hg)) (dbl1_le_Mz _ _ (Nat.le_refl _))))
      _ _ _ _ _ _ _ _ r (vb_var _ r _ hw) (vb_var _ r _ hw) (vb_var _ r _ hw) (vb_var _ r _ hw) (vb_var _ r _ hw)
      (vb_var _ r _ hw) (vb_var _ r _ hw) (vb_var _ r _ hw) hp hng hd hgB
      (n_le_Mz _ _ (bndE_list r .z)) hEB hE1 (n_le_Mz _ _ (bndE_list r (.s .z)))
      (n_le_Mz _ _ (bndE_nat r _)) (n_le_Mz _ _ (bndE_nat r _)) (n_le_Mz _ _ hpw) hX1 (sq_le_Mz _ _ hpw)
      (n_le_Mz _ _ hK) (n_le_Mz _ _ (bndE_nat r _)) (n_le_Mz _ _ (bndE_nat r _)) (n_le_Mz _ _ (bndE_nat r _))
      (n_le_Mz _ _ (bndE_nat r _))
  · intro z hz
    have ⟨_, _, _, r, ez, _⟩ := hz
    subst ez
    rw [decE_ok]
    exact Nat.le_refl _

/-- **its output on an input of RSE is the code of window 4's seed list on the element list.** -/
theorem seedE_out (q g0 : Nat) (g : List Nat) (r : Env GE) (hp : (r.get (.s (.s .z))) = q + 1)
    (hng : (r.get .z) = mapMd (q + 1) (mulL q (g0 :: g))) (hd : (r.get (.s (.s (.s .z)))) = g.length + 1) :
    den seedE (decE GE (cV (envCode r))) =
      Found.Pnp3146.seedN q (g0 :: g) (r.get (.s (.s (.s (.s (.s .z)))))) (r.get (.s (.s (.s (.s (.s (.s .z))))))) (mapL (qvN q (g0 :: g)) (vecs (r.get (.s .z)) (r.get (.s (.s (.s (.s .z))))))) (r.get (.s (.s (.s (.s (.s (.s (.s .z)))))))) := by
  rw [decE_ok]
  exact Found.Pnp3220.den_seedEls q g0 g _ _ _ _ _ _ _ _ r hp hng hd

end Found.Pnp3225

#print axioms Found.Pnp3225.bndE_nat
#print axioms Found.Pnp3225.bndE_list
#print axioms Found.Pnp3225.g2
#print axioms Found.Pnp3225.cf_seedE
#print axioms Found.Pnp3225.seedE_out
