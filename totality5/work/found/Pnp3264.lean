/-
  T330 piece 3264. found/Pnp3264 -- chain 3, step C3-7 s4 (TLA9f-18t-6): the front program meets window 4's seed
  condition. front_okL is front_ok of Pnp3241 with the length of the found polynomial h recorded (|h| = n'). With
  n' = e + 1, the quotient field F_q[x]/(h) has characteristic q + 1 and (q + 1)^(e + 1) elements (ffPoly_spec), so the
  table seedG over it satisfies SeedOK e B t (seedG_ok of AccSeedG). Hence on a padded front input the program FP
  outputs the code of a list V with SeedOK e B t V q (front_seedOK), the condition ff_consts of AccSatConsts asks of
  every prime.
    * uszF, front_okL, front_seedOK.
  CIC dependence: none.
-/
import found.Pnp3262
namespace Found.Pnp3264
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3116 (vl len_vl)
open Found.Pnp3118 (mapV mapV_vecs)
open Found.Pnp3121 (AllLt mkL vl_mkL vl_lt)
open Found.Pnp3128 (AllL len_vecs den_vecsT vecsT)
open Found.Pnp3130 (AllLtL seedI seedI_ok seedI_found seedI_irr)
open Found.Pnp3240 (GI hvF frontT den_frontT)
open Found.Pnp3241 (allLt_mapV len_of_memL len_mkL fin_aux)
open Found.Pnp3255 (RSFP)
open Found.Pnp3259 (EW)
open Found.Pnp3260 (padNeed)
open Found.Pnp3262 (FP FP_enc)
open LibAccQElems (vecs)

theorem uszF (m : Nat) (hp : LibZp.Prime1 (LibEulerCrit.k m)) :
    LibKumTowerList.usz (LibFpData.fpData m hp) + 1 = (LibFpData.fpData m hp).p1 + 1 := by
  show (LibKumUnits.erase _ _ _).length + 1 = _
  rw [LibFpData.fpData_U]
  rfl

/-- front_ok with the length of the found polynomial. -/
theorem front_okL (m : Nat) (hp : LibZp.Prime1 (LibEulerCrit.k m)) (r : Env GI) (e : Nat)
    (hE : r.get .z = vl (LibEulerCrit.k m) (LibLegSum.allZN m)) (hpv : r.get (.s .z) = LibEulerCrit.k m + 1)
    (hn : Nat.le 1 (r.get (.s (.s .z)))) (he : r.get (.s (.s (.s .z))) = e + 1) :
    Exists fun h : List (LibMod.ZN (LibEulerCrit.k m)) =>
    Exists fun hI : ResField.Irr (LibFpData.fpData m hp).K (LibAccFFPoly.bField (LibFpData.fpData m hp)) h =>
    Exists fun hh : 1 <= h.length => h.length = r.get (.s (.s .z)) /\
      den frontT r = LibAccSeedG.seedG (LibAccFFPoly.ffPoly (LibFpData.fpData m hp) h hI hh) e
        (r.get (.s (.s (.s (.s .z))))) (r.get (.s (.s (.s (.s (.s .z)))))) (LibEulerCrit.k m) := by
  have hl : den (vecsT (G := GI) (.var .z) (.var (.s (.s .z)))) r = vecs (vl (LibEulerCrit.k m) (LibLegSum.allZN m)) (r.get (.s (.s .z))) := by
    rw [den_vecsT]
    exact congrArg (fun E => vecs E (r.get (.s (.s .z)))) hE
  have hl2 : den (vecsT (G := GI) (.var .z) (.var (.s (.s .z)))) r =
      mapV (LibEulerCrit.k m) (vecs (LibLegSum.allZN m) (r.get (.s (.s .z)))) :=
    hl.trans (mapV_vecs _ _ _).symm
  have hf : (hvF r).1 = true := seedI_found (G := GI) m hp (r.get (.s (.s .z))) hn (.var .z) (.var (.s .z)) (vecsT (.var .z) (.var (.s (.s .z)))) .nil r hpv hE hl
  have hpair : hvF r = (true, (hvF r).2) := by
    show hvF r = ((true : Bool), (hvF r).2)
    rw [<- hf]
  have hok := seedI_ok (G := GI) (LibEulerCrit.k m) (.var .z) (.var (.s .z)) (vecsT (.var .z) (.var (.s (.s .z)))) .nil r hpv (hvF r).2 hpair
  have hlt : AllLtL (LibEulerCrit.k m + 1) (den (vecsT (G := GI) (.var .z) (.var (.s (.s .z)))) r) := by
    rw [hl2]
    exact allLt_mapV _ _
  have hglen : (hvF r).2.length = r.get (.s (.s .z)) := by
    have hm := hok.2
    rw [hl] at hm
    exact len_of_memL _ (len_vecs _ _) hm
  have hglt : AllLt (LibEulerCrit.k m + 1) (hvF r).2 := Found.Pnp3130.lt_of_memL _ hlt hok.2
  have hI := seedI_irr (G := GI) m hp (.var .z) (.var (.s .z)) (vecsT (.var .z) (.var (.s (.s .z)))) .nil r hpv hE hlt (hvF r).2 hpair
  have hlen : (mkL (LibEulerCrit.k m) (hvF r).2).length = r.get (.s (.s .z)) := (len_mkL _ _ hglt).trans hglen
  have hh : 1 <= (mkL (LibEulerCrit.k m) (hvF r).2).length := by
    rw [hlen]
    exact hn
  refine ⟨mkL (LibEulerCrit.k m) (hvF r).2, hI, hh, hlen, ?_⟩
  rw [den_frontT (LibEulerCrit.k m) r hpv]
  exact fin_aux m hp r e hE hpv he (hvF r).2 (vl_mkL _ _ hglt) hglen hI hh

/-- **on a padded front input the program outputs a seed list meeting SeedOK.** -/
theorem front_seedOK (m : Nat) (hp : LibZp.Prime1 (LibEulerCrit.k m)) (hq1 : 1 <= LibEulerCrit.k m) (r : Env GI)
    (pad : List Bool) (X N e : Nat)
    (hE : r.get .z = vl (LibEulerCrit.k m) (LibLegSum.allZN m)) (hpv : r.get (.s .z) = LibEulerCrit.k m + 1)
    (hne : r.get (.s (.s .z)) = e + 1) (he : r.get (.s (.s (.s .z))) = e + 1)
    (hX : Nat.le (LibEulerCrit.k m + 1) X) (h2 : Nat.le (r.get (.s (.s .z))) X) (h3 : Nat.le (r.get (.s (.s (.s .z)))) X)
    (h4 : Nat.le (r.get (.s (.s (.s (.s .z))))) X) (h5 : Nat.le (r.get (.s (.s (.s (.s (.s .z)))))) X)
    (hN1 : Nat.le (LibEulerCrit.k m + 1) N) (hN2 : Nat.le (r.get (.s (.s .z))) N)
    (hpad : Nat.le (padNeed (LibEulerCrit.k m + 1) (r.get (.s (.s .z))) (r.get (.s (.s (.s (.s (.s .z)))))) (EW X N)) pad.length) :
    RSFP (enc pad (cV (envCode r))) /\
    Exists fun V : List (List (List Nat)) => FP (enc pad (cV (envCode r))) = cV (vc (.list (.list (.list .nat))) V) /\
      LibAccMixedSeeds.SeedOK e (r.get (.s (.s (.s (.s .z))))) (r.get (.s (.s (.s (.s (.s .z)))))) V (LibEulerCrit.k m) := by
  have hn : Nat.le 1 (r.get (.s (.s .z))) := by rw [hne]; exact Nat.succ_le_succ (Nat.zero_le e)
  refine ⟨Found.Pnp3260.rsfp_pad m hp r pad X N hE hpv hn hX h2 h3 h4 h5 hN1 hN2 hpad, ?_⟩
  have ⟨h, hI, hh, hlen, hv⟩ := front_okL m hp r e hE hpv hn he
  refine ⟨_, by rw [FP_enc, hv], ?_⟩
  have hs := LibAccFFPoly.ffPoly_spec (LibFpData.fpData m hp) h hI hh
  refine LibAccSeedG.seedG_ok _ e _ _ (LibEulerCrit.k m) hq1 hp hs.1 ?_
  rw [hs.2, uszF m hp, hlen, hne]
  rfl

end Found.Pnp3264

#print axioms Found.Pnp3264.uszF
#print axioms Found.Pnp3264.front_okL
#print axioms Found.Pnp3264.front_seedOK
