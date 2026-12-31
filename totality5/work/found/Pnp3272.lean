/-
  T330 piece 3272. found/Pnp3272 -- chain 3, step C3-7 s4 (SeedTwo-5): the padded front input over the field with two
  elements. Pnp3257 and Pnp3260 with the F_2 seed search (Pnp3268): the found seed has the shape g0 :: g with entries
  below 2 (seed_shape2), the four size conditions give the domain RSFP (rsfp_of2), and a pad of length padNeed gives
  them (rsfp_pad2).
    * seed_shape2, rsfp_of2, lenE2, allBE2, rsfp_pad2.
  CIC dependence: none.
-/
import found.Pnp3260
import found.Pnp3268
namespace Found.Pnp3272
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3005 (allB)
open Found.Pnp3116 (vl len_vl)
open Found.Pnp3118 (mapV mapV_vecs)
open Found.Pnp3121 (AllLt vl_lt)
open Found.Pnp3128 (AllL len_vecs den_vecsT vecsT)
open Found.Pnp3130 (AllLtL seedI_ok)
open Found.Pnp3240 (GI hvF env8 envF)
open Found.Pnp3241 (allLt_mapV len_of_memL)
open Found.Pnp3255 (RSFP)
open Found.Pnp3257 (allB_of_lt len_rngA pow_pos1)
open Found.Pnp3259 (EW envB env8_le envF_le)
open Found.Pnp3260 (padNeed)
open LibAccQElems (vecs)

theorem seed_shape2 (r : Env GI)
    (hE : r.get .z = vl (1) (Found.Pnp3266.allZ1)) (hpv : r.get (.s .z) = 1 + 1)
    (hn : Nat.le 1 (r.get (.s (.s .z)))) :
    Exists fun g0 : Nat => Exists fun g : List Nat => (hvF r).2 = g0 :: g /\ r.get (.s (.s .z)) = g.length + 1 /\
      allB (1) (g0 :: g) := by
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
  revert hglen hglt
  cases (hvF r).2 with
  | nil =>
    intro hglen _
    exact absurd (Nat.le_trans hn (Nat.le_of_eq hglen.symm)) (Nat.not_succ_le_zero 0)
  | cons g0 g =>
    intro hglen hglt
    exact ⟨g0, g, rfl, hglen.symm, allB_of_lt _ _ hglt⟩

/-- **a front environment with padding large enough is a padded input of the front program.** -/
theorem rsfp_of2 (r : Env GI) (pad : List Bool)
    (hE : r.get .z = vl (1) (Found.Pnp3266.allZ1)) (hpv : r.get (.s .z) = 1 + 1)
    (hn : Nat.le 1 (r.get (.s (.s .z))))
    (hEK : Nat.le (Nat.pow (r.get .z).length (r.get (.s (.s .z)))) (enc pad (cV (envCode r))).length)
    (hK : Nat.le (Nat.pow (Nat.mul (Nat.pow (r.get .z).length (r.get (.s (.s .z)))) (Nat.pow (r.get .z).length (r.get (.s (.s .z)))))
      (r.get (.s (.s (.s (.s (.s .z))))))) (enc pad (cV (envCode r))).length)
    (hc8 : (cV (envCode (env8 r))).length <= (enc pad (cV (envCode r))).length)
    (hcF : (cV (envCode (envF (1) r))).length <= (enc pad (cV (envCode r))).length) :
    RSFP (enc pad (cV (envCode r))) := by
  have ⟨g0, g, hg, hn', hgB⟩ := seed_shape2 r hE hpv hn
  have hlen : (r.get .z).length = 1 + 1 :=
    (congrArg (fun l : List Nat => l.length) hE).trans ((len_vl _ _).trans ((Found.Pnp3088.map_len _ _).trans (len_rngA _)))
  have hE1 : 1 <= (r.get .z).length := by
    rw [hlen]
    exact Nat.succ_le_succ (Nat.zero_le _)
  have hEB : allB (1) (r.get .z) := by
    have h := allB_of_lt _ _ (vl_lt (1) (Found.Pnp3266.allZ1))
    exact hE ▸ h
  exact ⟨1, g0, g, r, pad, rfl, hg, hpv, hn', hgB, hEB, hE1, hEK, pow_pos1 _ hE1 _, hK, hc8, hcF⟩

theorem lenE2 : (vl (1) (Found.Pnp3266.allZ1)).length = 1 + 1 :=
  (len_vl _ _).trans ((Found.Pnp3088.map_len _ _).trans (Found.Pnp3257.len_rngA _))

theorem allBE2 : allB (1) (vl (1) (Found.Pnp3266.allZ1)) :=
  Found.Pnp3257.allB_of_lt _ _ (vl_lt _ _)

/-- **a pad of length padNeed gives a padded front input.** -/
theorem rsfp_pad2 (r : Env GI) (pad : List Bool) (X N : Nat)
    (hE : r.get .z = vl (1) (Found.Pnp3266.allZ1)) (hpv : r.get (.s .z) = 1 + 1)
    (hn : Nat.le 1 (r.get (.s (.s .z))))
    (hX : Nat.le (1 + 1) X) (h2 : Nat.le (r.get (.s (.s .z))) X) (h3 : Nat.le (r.get (.s (.s (.s .z)))) X)
    (h4 : Nat.le (r.get (.s (.s (.s (.s .z))))) X) (h5 : Nat.le (r.get (.s (.s (.s (.s (.s .z)))))) X)
    (hN1 : Nat.le (1 + 1) N) (hN2 : Nat.le (r.get (.s (.s .z))) N)
    (hpad : Nat.le (padNeed (1 + 1) (r.get (.s (.s .z))) (r.get (.s (.s (.s (.s (.s .z)))))) (EW X N)) pad.length) :
    RSFP (enc pad (cV (envCode r))) := by
  have ⟨g0, g, hg, hn', hgB⟩ := seed_shape2 r hE hpv hn
  have hqX : 1 <= X := Nat.le_trans (Nat.le_succ _) hX
  have hlen : (r.get .z).length = 1 + 1 := (congrArg (fun l : List Nat => l.length) hE).trans (lenE2)
  have hEB : allB X (r.get .z) := hE ▸ Found.Pnp3005.allB_mono _ X hqX _ (allBE2)
  have hEl : (r.get .z).length <= N := hlen ▸ hN1
  have h1 : Nat.le (r.get (.s .z)) X := hpv ▸ hX
  have hgX : allB X (hvF r).2 := hg ▸ Found.Pnp3005.allB_mono _ X hqX _ hgB
  have hgl : (hvF r).2.length <= N := by
    rw [hg]
    exact Nat.le_trans (Nat.le_of_eq hn'.symm) hN2
  have hP := Nat.le_trans hpad (Found.Pnp983.le_enc pad (cV (envCode r)))
  have hA : forall a b c d : Nat, a <= a + b + c + d := fun a b c d =>
    Nat.le_trans (Nat.le_add_right a b) (Nat.le_trans (Nat.le_add_right _ c) (Nat.le_add_right _ d))
  have hB : forall a b c d : Nat, b <= a + b + c + d := fun a b c d =>
    Nat.le_trans (Nat.le_add_left b a) (Nat.le_trans (Nat.le_add_right _ c) (Nat.le_add_right _ d))
  have hC : forall a b c d : Nat, c <= a + b + c + d := fun a b c d =>
    Nat.le_trans (Nat.le_add_left c (a + b)) (Nat.le_add_right _ d)
  have hD : forall a b c d : Nat, d <= a + b + c + d := fun a b c d => Nat.le_add_left d (a + b + c)
  refine rsfp_of2 r pad hE hpv hn ?_ ?_ ?_ ?_
  · rw [hlen]; exact Nat.le_trans (hA _ _ _ _) hP
  · rw [hlen]; exact Nat.le_trans (hB _ _ _ _) hP
  · exact Nat.le_trans (Nat.le_trans (env8_le X N r hEB hEl h1 h2 h3 h4 h5 hgX hgl) (hC _ _ _ _)) hP
  · exact Nat.le_trans (Nat.le_trans (envF_le X N (1) r hqX hEB hEl h1 h2 h3 h4 h5 hgl) (hD _ _ _ _)) hP

end Found.Pnp3272

#print axioms Found.Pnp3272.seed_shape2
#print axioms Found.Pnp3272.rsfp_of2
#print axioms Found.Pnp3272.lenE2
#print axioms Found.Pnp3272.allBE2
#print axioms Found.Pnp3272.rsfp_pad2
