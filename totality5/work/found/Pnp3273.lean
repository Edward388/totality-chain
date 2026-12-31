/-
  T330 piece 3273. found/Pnp3273 -- chain 3, step C3-7 s4 (SeedTwo-6): the front program meets the seed condition at
  the prime 2. Pnp3241 and Pnp3264 with the F_2 pieces (Pnp3266-3272): the front term outputs window 4's seed list
  over a found irreducible h of length n' over F_2 (fin_aux2, front_okL2), and with n' = e + 1 the program FP outputs
  on a padded input the code of a list V with SeedOK e B t V 1 (front_seedOK2). With front_seedOK (Pnp3264) every
  prime of ff_consts is covered (q = 1 here, q = 2(m + 1) there).
    * fin_aux2, front_okL2, front_seedOK2.
  CIC dependence: none.
-/
import found.Pnp3264
import found.Pnp3270
import found.Pnp3272
namespace Found.Pnp3273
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

open Found.Pnp3241 (envFv)
open Found.Pnp3225 (seedE)

theorem fin_aux2 (r : Env GI) (e : Nat)
    (hE : r.get .z = vl (1) (Found.Pnp3266.allZ1)) (hpv : r.get (.s .z) = 1 + 1)
    (he : r.get (.s (.s (.s .z))) = e + 1) :
    forall (g : List Nat), vl (1) (mkL (1) g) = g -> g.length = r.get (.s (.s .z)) ->
    forall (hI : ResField.Irr (Found.Pnp3266.z2Data).K (LibAccFFPoly.bField (Found.Pnp3266.z2Data)) (mkL (1) g))
      (hh : 1 <= (mkL (1) g).length),
      den Found.Pnp3225.seedE (envFv (1) g r) =
        LibAccSeedG.seedG (LibAccFFPoly.ffPoly (Found.Pnp3266.z2Data) (mkL (1) g) hI hh) e
          (r.get (.s (.s (.s (.s .z))))) (r.get (.s (.s (.s (.s (.s .z)))))) (1)
  | [], _, _, _, hh => (Nat.not_succ_le_zero 0 hh).elim
  | g0 :: g', hv, hglen, hI, hh =>
    (congrArg (den Found.Pnp3225.seedE) (Found.Pnp3214.decE_ok (envFv (1) (g0 :: g') r))).symm.trans <|
    Found.Pnp3270.seedE_ff2 (mkL (1) (g0 :: g')) hI hh e _ _ g0 g' hv (envFv (1) (g0 :: g') r)
      hpv rfl
      hglen.symm (hE.trans (Found.Pnp3148.vl_map _ _))
      ((len_vl _ _).symm.trans ((congrArg List.length hv).trans hglen)).symm he rfl rfl

/-- front_ok with the length of the found polynomial. -/
theorem front_okL2 (r : Env GI) (e : Nat)
    (hE : r.get .z = vl (1) (Found.Pnp3266.allZ1)) (hpv : r.get (.s .z) = 1 + 1)
    (hn : Nat.le 1 (r.get (.s (.s .z)))) (he : r.get (.s (.s (.s .z))) = e + 1) :
    Exists fun h : List (LibMod.ZN (1)) =>
    Exists fun hI : ResField.Irr (Found.Pnp3266.z2Data).K (LibAccFFPoly.bField (Found.Pnp3266.z2Data)) h =>
    Exists fun hh : 1 <= h.length => h.length = r.get (.s (.s .z)) /\
      den frontT r = LibAccSeedG.seedG (LibAccFFPoly.ffPoly (Found.Pnp3266.z2Data) h hI hh) e
        (r.get (.s (.s (.s (.s .z))))) (r.get (.s (.s (.s (.s (.s .z)))))) (1) := by
  have hl : den (vecsT (G := GI) (.var .z) (.var (.s (.s .z)))) r = vecs (vl (1) (Found.Pnp3266.allZ1)) (r.get (.s (.s .z))) := by
    rw [den_vecsT]
    exact congrArg (fun E => vecs E (r.get (.s (.s .z)))) hE
  have hl2 : den (vecsT (G := GI) (.var .z) (.var (.s (.s .z)))) r =
      mapV (1) (vecs (Found.Pnp3266.allZ1) (r.get (.s (.s .z)))) :=
    hl.trans (mapV_vecs _ _ _).symm
  have hf : (hvF r).1 = true := Found.Pnp3268.seedI_found2 (G := GI) (r.get (.s (.s .z))) hn (.var .z) (.var (.s .z)) (vecsT (.var .z) (.var (.s (.s .z)))) .nil r hpv hE hl
  have hpair : hvF r = (true, (hvF r).2) := by
    show hvF r = ((true : Bool), (hvF r).2)
    rw [<- hf]
  have hok := seedI_ok (G := GI) (1) (.var .z) (.var (.s .z)) (vecsT (.var .z) (.var (.s (.s .z)))) .nil r hpv (hvF r).2 hpair
  have hlt : AllLtL (1 + 1) (den (vecsT (G := GI) (.var .z) (.var (.s (.s .z)))) r) := by
    rw [hl2]
    exact allLt_mapV _ _
  have hglen : (hvF r).2.length = r.get (.s (.s .z)) := by
    have hm := hok.2
    rw [hl] at hm
    exact len_of_memL _ (len_vecs _ _) hm
  have hglt : AllLt (1 + 1) (hvF r).2 := Found.Pnp3130.lt_of_memL _ hlt hok.2
  have hI := Found.Pnp3268.seedI_irr2 (G := GI) (.var .z) (.var (.s .z)) (vecsT (.var .z) (.var (.s (.s .z)))) .nil r hpv hE hlt (hvF r).2 hpair
  have hlen : (mkL (1) (hvF r).2).length = r.get (.s (.s .z)) := (len_mkL _ _ hglt).trans hglen
  have hh : 1 <= (mkL (1) (hvF r).2).length := by
    rw [hlen]
    exact hn
  refine ⟨mkL (1) (hvF r).2, hI, hh, hlen, ?_⟩
  rw [den_frontT (1) r hpv]
  exact fin_aux2 r e hE hpv he (hvF r).2 (vl_mkL _ _ hglt) hglen hI hh

/-- **on a padded front input the program outputs a seed list meeting SeedOK.** -/
theorem front_seedOK2 (r : Env GI)
    (pad : List Bool) (X N e : Nat)
    (hE : r.get .z = vl (1) (Found.Pnp3266.allZ1)) (hpv : r.get (.s .z) = 1 + 1)
    (hne : r.get (.s (.s .z)) = e + 1) (he : r.get (.s (.s (.s .z))) = e + 1)
    (hX : Nat.le (1 + 1) X) (h2 : Nat.le (r.get (.s (.s .z))) X) (h3 : Nat.le (r.get (.s (.s (.s .z)))) X)
    (h4 : Nat.le (r.get (.s (.s (.s (.s .z))))) X) (h5 : Nat.le (r.get (.s (.s (.s (.s (.s .z)))))) X)
    (hN1 : Nat.le (1 + 1) N) (hN2 : Nat.le (r.get (.s (.s .z))) N)
    (hpad : Nat.le (padNeed (1 + 1) (r.get (.s (.s .z))) (r.get (.s (.s (.s (.s (.s .z)))))) (EW X N)) pad.length) :
    RSFP (enc pad (cV (envCode r))) /\
    Exists fun V : List (List (List Nat)) => FP (enc pad (cV (envCode r))) = cV (vc (.list (.list (.list .nat))) V) /\
      LibAccMixedSeeds.SeedOK e (r.get (.s (.s (.s (.s .z))))) (r.get (.s (.s (.s (.s (.s .z)))))) V (1) := by
  have hn : Nat.le 1 (r.get (.s (.s .z))) := by rw [hne]; exact Nat.succ_le_succ (Nat.zero_le e)
  refine ⟨Found.Pnp3272.rsfp_pad2 r pad X N hE hpv hn hX h2 h3 h4 h5 hN1 hN2 hpad, ?_⟩
  have ⟨h, hI, hh, hlen, hv⟩ := front_okL2 r e hE hpv hn he
  refine ⟨_, by rw [FP_enc, hv], ?_⟩
  have hs := LibAccFFPoly.ffPoly_spec (Found.Pnp3266.z2Data) h hI hh
  refine LibAccSeedG.seedG_ok _ e _ _ 1 (Nat.le_refl 1) LibF2Data.prime1_one hs.1 ?_
  rw [hs.2, Found.Pnp3266.z2_usz, hlen, hne]
  rfl

end Found.Pnp3273

#print axioms Found.Pnp3273.fin_aux2
#print axioms Found.Pnp3273.front_okL2
#print axioms Found.Pnp3273.front_seedOK2
