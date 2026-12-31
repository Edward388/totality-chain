/-
  T330 piece 3215. found/Pnp3215 -- chain 3, step C3-7 s4 (TLA9f-18n-2): the seed table as one register program. The
  input is the code of an environment of the seed context GS (ng, els', p, d, E, n, t) whose values describe a seed field
  (p = q + 1, ng from the modulus g0 :: g, d = |g| + 1, the element list els' bounded by q and |g| + 1 and non-empty) and
  whose length covers the tuple count |els'|^(2t) and |g| + 1 (RS). Every number and list length in the input is at most
  the input length (bnd_nat, bnd_els), so all side conditions of vb_seedV (Pnp3212) hold with M = N = B = T = K = Mz |z|
  (Mz n = 4n + n*n + 1), and cf_of_VB (Pnp3047) with the width WsdPE (Pnp3209) gives the seed table seedV as a CompF on
  RS (cf_seedV).
    * Mz, PM, pe_PM, n_le_Mz, add_le_Mz, sq_le_Mz, aqq_le_Mz, lt_Mz, dbl1_le_Mz, Mz_le_W, RS, bnd_nat, bnd_els, cf_seedV.
  CIC dependence: none.
-/
import found.Pnp3214
import found.Pnp3212
import found.Pnp3047
namespace Found.Pnp3215
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3 (PE pe)
open Found.Owf219 (CompF cf_id)
open Found.Pnp3001 (VB)
open Found.Pnp3047 (cf_of_VB)
open Found.Pnp3055 (mapMd)
open Found.Pnp3057 (mulL)
open Found.Pnp3204 (Bd)
open Found.Pnp3209 (Wsd WsdPE pe_wsd w_h3)
open Found.Pnp3212 (GS seedV vb_seedV var_le)
open Found.Pnp3214 (decE decE_ok nat_le_code len_le_vc)

/-- the one parameter: Mz n = n + n + n + n + n * n + 1. -/
def Mz (n : Nat) : Nat := n + n + n + n + n * n + 1

def PM : PE := .add (.add (.add (.add (.add .x .x) .x) .x) (.mul .x .x)) (.c 1)

theorem pe_PM (k : Nat) : pe PM k = Mz k := rfl

theorem n4 (n : Nat) : n + n <= n + n + n + n :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

theorem n_le_Mz (n a : Nat) (h : a <= n) : a <= Mz n :=
  Nat.le_trans h (Nat.le_trans (Nat.le_add_right n n) (Nat.le_trans (n4 n)
    (Nat.le_trans (Nat.le_add_right _ (n * n)) (Nat.le_succ _))))

theorem add_le_Mz (n a b : Nat) (ha : a <= n) (hb : b <= n) : a + b <= Mz n :=
  Nat.le_trans (Nat.add_le_add ha hb) (Nat.le_trans (n4 n) (Nat.le_trans (Nat.le_add_right _ (n * n)) (Nat.le_succ _)))

theorem sq_le_Mz (n a : Nat) (h : a <= n) : a * a <= Mz n :=
  Nat.le_trans (Nat.mul_le_mul h h) (Nat.le_trans (Nat.le_add_left (n * n) (n + n + n + n)) (Nat.le_succ _))

theorem aqq_le_Mz (n q : Nat) (h : q <= n) : q + q * q <= Mz n :=
  Nat.le_trans (Nat.add_le_add (Nat.le_trans h (Nat.le_trans (Nat.le_add_right n n) (n4 n))) (Nat.mul_le_mul h h))
    (Nat.le_succ _)

theorem lt_Mz (n a : Nat) (h : a <= n) : Nat.lt a (Mz n) :=
  Nat.lt_succ_of_le (Nat.le_trans h (Nat.le_trans (Nat.le_add_right n n) (Nat.le_trans (n4 n) (Nat.le_add_right _ _))))

theorem dbl1_le_Mz (n a : Nat) (h : a <= n) : a + a + 1 <= Mz n :=
  Nat.succ_le_succ (Nat.le_trans (Nat.add_le_add h h) (Nat.le_trans (n4 n) (Nat.le_add_right _ _)))

theorem Mz_le_W (M N B T K : Nat) : M <= Wsd M N B T K :=
  have h1 : M <= 6 * M := Nat.le_trans (Nat.le_add_left M (5 * M)) (Nat.le_of_eq (Nat.succ_mul 5 M).symm)
  have h2 : 6 * M + 2 <= 3 * (6 * M + 2) :=
    Nat.le_trans (Nat.le_add_left _ (2 * (6 * M + 2))) (Nat.le_of_eq (Nat.succ_mul 2 (6 * M + 2)).symm)
  Nat.le_trans (Nat.le_trans h1 (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_trans h2 (Nat.le_add_right _ 2))))
    (w_h3 M N B T K)

/-- the inputs: codes of seed contexts whose length covers the tuple count. -/
def RS (z : List Bool) : Prop :=
  Exists fun q : Nat => Exists fun g0 : Nat => Exists fun g : List Nat => Exists fun r : Env GS =>
    z = cV (envCode r) /\ r.get (.s (.s .z)) = q + 1 /\ r.get .z = mapMd (q + 1) (mulL q (g0 :: g)) /\
    r.get (.s (.s (.s .z))) = g.length + 1 /\ Bd q (g.length + 1) (r.get (.s .z)) /\ 1 <= (r.get (.s .z)).length /\
    Nat.le (Nat.pow ((r.get (.s .z)).length * (r.get (.s .z)).length) (r.get (.s (.s (.s (.s (.s (.s .z)))))))) z.length /\
    g.length + 1 <= z.length

theorem bnd_nat (r : Env GS) (v : Var GS .nat) : Nat.le (r.get v) (cV (envCode r)).length :=
  Nat.le_trans (nat_le_code _) (var_le r v)

theorem bnd_els (r : Env GS) : (r.get (.s .z)).length <= (cV (envCode r)).length :=
  Nat.le_trans (len_le_vc _ _) (var_le r (.s .z))

/-- **the seed table as one register program on RS.** -/
theorem cf_seedV : CompF RS (fun z => cV (vc (.list (.list (.list .nat))) (den seedV (decE GS z)))) := by
  refine cf_of_VB seedV RS (fun z => z) (decE GS) (WsdPE PM PM PM PM PM) .x (cf_id RS) ?_ ?_ ?_
  · intro z hz
    have ⟨_, _, _, r, ez, _⟩ := hz
    subst ez
    rw [decE_ok]
  · intro z hz
    have ⟨q, g0, g, r, ez, hp, hng, hd, hX, hX1, hK, hg⟩ := hz
    subst ez
    rw [decE_ok, pe_wsd, pe_PM]
    have hq : q + 1 <= (cV (envCode r)).length := hp ▸ bnd_nat r (.s (.s .z))
    have hq' : q <= (cV (envCode r)).length := Nat.le_trans (Nat.le_succ q) hq
    have hE := bnd_els r
    exact vb_seedV q g0 _ _ _ _ _ g (Nat.le_refl _) (aqq_le_Mz _ q hq') (add_le_Mz _ q q hq' hq') (lt_Mz _ _ hq)
      (n_le_Mz _ _ hg) (Nat.le_trans (Nat.succ_le_succ (Nat.add_le_add hg hg)) (dbl1_le_Mz _ _ (Nat.le_refl _)))
      (n_le_Mz _ _ hg) r (Nat.le_trans (n_le_Mz _ _ (Nat.le_refl _)) (Mz_le_W _ _ _ _ _)) hp hng hd hX hX1
      (sq_le_Mz _ _ hE) (Nat.le_trans hK (n_le_Mz _ _ (Nat.le_refl _))) (n_le_Mz _ _ (bnd_nat r _))
      (n_le_Mz _ _ (bnd_nat r _)) (n_le_Mz _ _ (bnd_nat r _)) (n_le_Mz _ _ (bnd_nat r _))
  · intro z hz
    have ⟨_, _, _, r, ez, _⟩ := hz
    subst ez
    rw [decE_ok]
    exact Nat.le_refl _

end Found.Pnp3215

#print axioms Found.Pnp3215.pe_PM
#print axioms Found.Pnp3215.n4
#print axioms Found.Pnp3215.n_le_Mz
#print axioms Found.Pnp3215.add_le_Mz
#print axioms Found.Pnp3215.sq_le_Mz
#print axioms Found.Pnp3215.aqq_le_Mz
#print axioms Found.Pnp3215.lt_Mz
#print axioms Found.Pnp3215.dbl1_le_Mz
#print axioms Found.Pnp3215.Mz_le_W
#print axioms Found.Pnp3215.bnd_nat
#print axioms Found.Pnp3215.bnd_els
#print axioms Found.Pnp3215.cf_seedV
