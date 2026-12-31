/-
  T330 piece 3257. found/Pnp3257 -- chain 3, step C3-7 s4 (TLA9f-18t-2): the structural conditions of RSFP from the
  front environment. With E' = vl q (allZN m), p = q + 1 (q = k m prime) and n' >= 1, the search finds a seed value list
  g0 :: g of length n' with all values at most q (seed_shape, from seedI_found and seedI_ok of Pnp3130), E' has values
  at most q and length q + 1 >= 1, and every power of a positive base is positive. So only the size conditions of the
  padded input remain (rsfp_of).
    * allB_of_lt, len_rngA, pow_pos1, seed_shape, rsfp_of.
  CIC dependence: none.
-/
import found.Pnp3241
import found.Pnp3255
import found.Pnp3088
import found.Pnp464
namespace Found.Pnp3257
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3005 (allB)
open Found.Pnp3116 (vl len_vl)
open Found.Pnp3118 (mapV mapV_vecs)
open Found.Pnp3121 (AllLt vl_lt)
open Found.Pnp3128 (AllL len_vecs den_vecsT vecsT)
open Found.Pnp3130 (AllLtL seedI_ok seedI_found)
open Found.Pnp3240 (GI hvF env8 envF)
open Found.Pnp3241 (allLt_mapV len_of_memL)
open Found.Pnp3255 (RSFP)
open LibAccQElems (vecs)

theorem allB_of_lt (q : Nat) : forall l : List Nat, AllLt (q + 1) l -> allB q l
  | [], _ => True.intro
  | _ :: l, h => ⟨Nat.le_of_lt_succ h.1, allB_of_lt q l h.2⟩

theorem len_rngA : forall n : Nat, (LibSum.rng n).length = n
  | 0 => rfl
  | n + 1 => (Found.Pnp464.len_app (LibSum.rng n) [n]).trans (congrArg Nat.succ (len_rngA n))

theorem pow_pos1 (a : Nat) (ha : 1 <= a) : forall n : Nat, 1 <= Nat.pow a n
  | 0 => Nat.le_refl 1
  | n + 1 => Nat.le_trans (Nat.le_of_eq (Nat.one_mul 1).symm) (Nat.mul_le_mul (pow_pos1 a ha n) ha)

/-- **the search finds a seed value list of the right shape.** -/
theorem seed_shape (m : Nat) (hp : LibZp.Prime1 (LibEulerCrit.k m)) (r : Env GI)
    (hE : r.get .z = vl (LibEulerCrit.k m) (LibLegSum.allZN m)) (hpv : r.get (.s .z) = LibEulerCrit.k m + 1)
    (hn : Nat.le 1 (r.get (.s (.s .z)))) :
    Exists fun g0 : Nat => Exists fun g : List Nat => (hvF r).2 = g0 :: g /\ r.get (.s (.s .z)) = g.length + 1 /\
      allB (LibEulerCrit.k m) (g0 :: g) := by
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
  revert hglen hglt
  cases (hvF r).2 with
  | nil =>
    intro hglen _
    exact absurd (Nat.le_trans hn (Nat.le_of_eq hglen.symm)) (Nat.not_succ_le_zero 0)
  | cons g0 g =>
    intro hglen hglt
    exact ⟨g0, g, rfl, hglen.symm, allB_of_lt _ _ hglt⟩

/-- **a front environment with padding large enough is a padded input of the front program.** -/
theorem rsfp_of (m : Nat) (hp : LibZp.Prime1 (LibEulerCrit.k m)) (r : Env GI) (pad : List Bool)
    (hE : r.get .z = vl (LibEulerCrit.k m) (LibLegSum.allZN m)) (hpv : r.get (.s .z) = LibEulerCrit.k m + 1)
    (hn : Nat.le 1 (r.get (.s (.s .z))))
    (hEK : Nat.le (Nat.pow (r.get .z).length (r.get (.s (.s .z)))) (enc pad (cV (envCode r))).length)
    (hK : Nat.le (Nat.pow (Nat.mul (Nat.pow (r.get .z).length (r.get (.s (.s .z)))) (Nat.pow (r.get .z).length (r.get (.s (.s .z)))))
      (r.get (.s (.s (.s (.s (.s .z))))))) (enc pad (cV (envCode r))).length)
    (hc8 : (cV (envCode (env8 r))).length <= (enc pad (cV (envCode r))).length)
    (hcF : (cV (envCode (envF (LibEulerCrit.k m) r))).length <= (enc pad (cV (envCode r))).length) :
    RSFP (enc pad (cV (envCode r))) := by
  have ⟨g0, g, hg, hn', hgB⟩ := seed_shape m hp r hE hpv hn
  have hlen : (r.get .z).length = LibEulerCrit.k m + 1 :=
    (congrArg (fun l : List Nat => l.length) hE).trans ((len_vl _ _).trans ((Found.Pnp3088.map_len _ _).trans (len_rngA _)))
  have hE1 : 1 <= (r.get .z).length := by
    rw [hlen]
    exact Nat.succ_le_succ (Nat.zero_le _)
  have hEB : allB (LibEulerCrit.k m) (r.get .z) := by
    have h := allB_of_lt _ _ (vl_lt (LibEulerCrit.k m) (LibLegSum.allZN m))
    exact hE ▸ h
  exact ⟨LibEulerCrit.k m, g0, g, r, pad, rfl, hg, hpv, hn', hgB, hEB, hE1, hEK, pow_pos1 _ hE1 _, hK, hc8, hcF⟩

end Found.Pnp3257

#print axioms Found.Pnp3257.allB_of_lt
#print axioms Found.Pnp3257.len_rngA
#print axioms Found.Pnp3257.pow_pos1
#print axioms Found.Pnp3257.seed_shape
#print axioms Found.Pnp3257.rsfp_of
