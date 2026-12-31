/-
  T330 piece 3250. found/Pnp3250 -- chain 3, step C3-7 s4 (TLA9f-18s-9): the seed table is bounded on the
  seed-table environment of the front term. With all size parameters equal to one bound X that also bounds the code of
  envF q r, the found seed (hvF r).2 = g0 :: g of length n' and the size conditions of Pnp3220 at X, seedE has bounded
  values at width WT X X X X X on envF q r (vb_seedEF, from vb_seedEls Pnp3220 and vb_var Pnp3212).
    * vb_seedEF.
  CIC dependence: none.
-/
import found.Pnp3249
import found.Pnp3225
namespace Found.Pnp3250
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3005 (allB)
open Found.Pnp3055 (mapMd)
open Found.Pnp3057 (mulL len_mulL)
open Found.Pnp3169 (allB_mapMd len_mapMd)
open Found.Pnp3212 (vb_var)
open Found.Pnp3215 (Mz_le_W)
open Found.Pnp3218 (WT le_WT)
open Found.Pnp3225 (GE seedE)
open Found.Pnp3240 (GI hvF envF)

/-- **the seed table is bounded on the front term's seed-table environment.** -/
theorem vb_seedEF (q g0 X : Nat) (g : List Nat) (r : Env GI)
    (hX : (cV (envCode (envF q r))).length <= X) (hg : (hvF r).2 = g0 :: g)
    (hp : r.get (.s .z) = q + 1) (hn' : r.get (.s (.s .z)) = g.length + 1)
    (hAA : q + q * q <= X) (hq2 : q + q <= X) (hq1 : Nat.lt (q + 1) X)
    (hDM : g.length + 1 <= X) (hN2 : g.length + 1 + (g.length + 1) + 1 <= X) (hDN : g.length + 1 + 1 <= X)
    (hEB : allB q (r.get .z)) (hE1 : 1 <= (r.get .z).length) (hEN : (r.get .z).length <= X)
    (hEK : Nat.le (Nat.pow (r.get .z).length (r.get (.s (.s .z)))) X) (hX1 : 1 <= Nat.pow (r.get .z).length (r.get (.s (.s .z))))
    (hXX : Nat.le (Nat.mul (Nat.pow (r.get .z).length (r.get (.s (.s .z)))) (Nat.pow (r.get .z).length (r.get (.s (.s .z))))) X)
    (hK : Nat.le (Nat.pow (Nat.mul (Nat.pow (r.get .z).length (r.get (.s (.s .z)))) (Nat.pow (r.get .z).length (r.get (.s (.s .z)))))
      (r.get (.s (.s (.s (.s (.s .z))))))) X)
    (htT : Nat.le (r.get (.s (.s (.s (.s (.s .z)))))) X) (hnM : Nat.le (r.get (.s (.s (.s (.s .z))))) X) :
    VB (WT X X X X X) seedE (envF q r) := by
  have hw : (cV (envCode (envF q r))).length <= WT X X X X X := Nat.le_trans hX (le_WT (Mz_le_W X X X X X))
  have hng : den (G := GE) (.var .z) (envF q r) = mapMd (q + 1) (mulL q (g0 :: g)) :=
    congrArg (fun l => mapMd (q + 1) (mulL q l)) hg
  have hnX : Nat.le (r.get (.s (.s .z))) X := Nat.le_trans (Nat.le_of_eq hn') hDM
  exact Found.Pnp3220.vb_seedEls q g0 X X X X X g (Nat.le_refl X) hAA hq2 hq1 hDM hN2 hDM hDN
    (.var .z) (.var (.s .z)) (.var (.s (.s .z))) (.var (.s (.s (.s .z)))) (.var (.s (.s (.s (.s .z)))))
    (.var (.s (.s (.s (.s (.s .z)))))) (.var (.s (.s (.s (.s (.s (.s .z))))))) (.var (.s (.s (.s (.s (.s (.s (.s .z))))))))
    (envF q r) (vb_var _ _ _ hw) (vb_var _ _ _ hw) (vb_var _ _ _ hw) (vb_var _ _ _ hw) (vb_var _ _ _ hw) (vb_var _ _ _ hw)
    (vb_var _ _ _ hw) (vb_var _ _ _ hw) hp hng hn'
    (Eq.mpr (congrArg (allB q) hng) (allB_mapMd q _))
    (Eq.mpr (congrArg (fun l : List Nat => l.length <= X) hng)
      (Nat.le_trans (Nat.le_of_eq ((len_mapMd (q + 1) _).trans (len_mulL q _))) hDM))
    hEB hE1 hEN hnX hnX hEK hX1 hXX hK htT hnM hnM hnM

end Found.Pnp3250

#print axioms Found.Pnp3250.vb_seedEF
