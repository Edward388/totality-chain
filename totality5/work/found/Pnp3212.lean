/-
  T330 piece 3212. found/Pnp3212 -- chain 3, step C3-7 s4 (TLA9f-18m): the seed table on an environment of variables. A
  variable's value code is at most the environment code (var_le), so every variable satisfies the value bound VB at any
  width that covers the environment code (vb_var). seedV is seedT (Pnp3152) on the seven variables of the context GS
  (ng, els', p, d, E, n, t), and vb_seedV bounds it by the single width Wsd (vb_seedW, Pnp3209) once the environment code
  is at most Wsd.
    * var_le, vb_var, GS, seedV, vb_seedV.
  CIC dependence: none.
-/
import found.Pnp3209
import found.Pnp2439
namespace Found.Pnp3212
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3055 (mapMd)
open Found.Pnp3057 (mulL)
open Found.Pnp3152 (seedT)
open Found.Pnp3204 (Bd)
open Found.Pnp3209 (Wsd vb_seedW)

/-- **a variable's value code is at most the environment code.** -/
theorem var_le : forall {G : List Ty} {t : Ty} (r : Env G) (v : Var G t),
    (cV (vc t (r.get v))).length <= (cV (envCode r)).length
  | _, _, .cons _ _, .z => Found.Pnp2439.le_encL _ _
  | _, _, .cons _ r, .s v => Nat.le_trans (var_le r v) (Found.Pnp2439.le_encR _ _)

theorem vb_var {G : List Ty} {t : Ty} (W : Nat) (r : Env G) (v : Var G t) (h : (cV (envCode r)).length <= W) :
    VB W (.var v) r :=
  Nat.le_trans (var_le r v) h

/-- the context of the seed table: ng, els', p, d, E, n, t. -/
abbrev GS : List Ty := [.list .nat, .list (.list .nat), .nat, .nat, .nat, .nat, .nat]

/-- the seed table on the seven variables. -/
def seedV : Tm GS (.list (.list (.list .nat))) :=
  seedT (.var .z) (.var (.s .z)) (.var (.s (.s .z))) (.var (.s (.s (.s .z)))) (.var (.s (.s (.s (.s .z)))))
    (.var (.s (.s (.s (.s (.s .z)))))) (.var (.s (.s (.s (.s (.s (.s .z)))))))

/-- **the seed table on the variables is bounded by Wsd.** -/
theorem vb_seedV (q g0 M N B T K : Nat) (g : List Nat) (hNM : N <= M)
    (hAA : q + q * q <= M) (hq2 : q + q <= M) (hq1 : Nat.lt (q + 1) M)
    (hDM : g.length + 1 <= M) (hN2 : g.length + 1 + (g.length + 1) + 1 <= N) (hDB : g.length + 1 <= B)
    (r : Env GS) (hr : (cV (envCode r)).length <= Wsd M N B T K)
    (hp : r.get (.s (.s .z)) = q + 1) (hng : r.get .z = mapMd (q + 1) (mulL q (g0 :: g)))
    (hd : r.get (.s (.s (.s .z))) = g.length + 1)
    (hX : Bd q (g.length + 1) (r.get (.s .z))) (hX1 : 1 <= (r.get (.s .z)).length)
    (hXX : Nat.le ((r.get (.s .z)).length * (r.get (.s .z)).length) K)
    (hK : Nat.le (Nat.pow ((r.get (.s .z)).length * (r.get (.s .z)).length) (r.get (.s (.s (.s (.s (.s (.s .z)))))))) K)
    (htT : Nat.le (r.get (.s (.s (.s (.s (.s (.s .z))))))) T)
    (hnM : Nat.le (r.get (.s (.s (.s (.s (.s .z)))))) M) (hnN : Nat.le (r.get (.s (.s (.s (.s (.s .z)))))) N)
    (hnB : Nat.le (r.get (.s (.s (.s (.s (.s .z)))))) B) :
    VB (Wsd M N B T K) seedV r :=
  vb_seedW q g0 M N B T K g hNM hAA hq2 hq1 hDM hN2 hDB _ _ _ _ _ _ _ r
    (vb_var _ r _ hr) (vb_var _ r _ hr) (vb_var _ r _ hr) (vb_var _ r _ hr) (vb_var _ r _ hr) (vb_var _ r _ hr)
    (vb_var _ r _ hr) hp hng hd hX hX1 hXX hK htT hnM hnN hnB

end Found.Pnp3212

#print axioms Found.Pnp3212.var_le
#print axioms Found.Pnp3212.vb_var
#print axioms Found.Pnp3212.vb_seedV
