/-
  T330 piece 3241. found/Pnp3241 -- chain 3, step C3-7 s4 (TLA9f-18r-2): the front term outputs window 4's seed list.
  For the prime field p = k m + 1 (fpData m hp), element values E' = vl allZN, p, n' >= 1 and e + 1 in the input
  environment, the search in frontT (Pnp3240) finds a value list g of length n' with entries below p, so h = mkL g is a
  monic irreducible of degree n' over F_p (seedI_found, seedI_ok, seedI_irr of Pnp3130), and frontT outputs window 4's
  seed list seedG over ffPoly (fpData m hp) h (front_ok, from den_frontT and seedE_ff of Pnp3237).
    * allLt_mapV, len_of_memL, len_mkL, envFv, fin_aux, front_ok.
  CIC dependence: none.
-/
import found.Pnp3240
namespace Found.Pnp3241
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp3116 (vl len_vl)
open Found.Pnp3118 (mapV mapV_vecs)
open Found.Pnp3121 (AllLt mkL vl_mkL vl_lt)
open Found.Pnp3128 (AllL len_vecs den_vecsT vecsT)
open Found.Pnp3130 (AllLtL seedI seedI_ok seedI_found seedI_irr)
open Found.Pnp3240 (GI hvF envF frontT den_frontT)
open LibAccQElems (vecs)

theorem allLt_mapV (q : Nat) : forall V : List (List (LibMod.ZN q)), AllLtL (q + 1) (mapV q V)
  | [] => True.intro
  | v :: V => ⟨vl_lt q v, allLt_mapV q V⟩

theorem len_of_memL (n : Nat) {g : List Nat} : forall {V : List (List Nat)}, AllL n V -> List.Mem g V -> g.length = n
  | _ :: _, h, List.Mem.head _ => h.1
  | _ :: _, h, List.Mem.tail _ hm => len_of_memL n h.2 hm

theorem len_mkL (q : Nat) (g : List Nat) (h : AllLt (q + 1) g) : (mkL q g).length = g.length :=
  (len_vl q (mkL q g)).symm.trans (congrArg List.length (vl_mkL q g h))

/-- the seed-table environment for a given seed value list g. -/
def envFv (q : Nat) (g : List Nat) (r : Env GI) : Env Found.Pnp3225.GE :=
  .cons (Found.Pnp3055.mapMd (q + 1) (Found.Pnp3057.mulL q g)) (Found.Pnp3240.env7 r)

theorem fin_aux (m : Nat) (hp : LibZp.Prime1 (LibEulerCrit.k m)) (r : Env GI) (e : Nat)
    (hE : r.get .z = vl (LibEulerCrit.k m) (LibLegSum.allZN m)) (hpv : r.get (.s .z) = LibEulerCrit.k m + 1)
    (he : r.get (.s (.s (.s .z))) = e + 1) :
    forall (g : List Nat), vl (LibEulerCrit.k m) (mkL (LibEulerCrit.k m) g) = g -> g.length = r.get (.s (.s .z)) ->
    forall (hI : ResField.Irr (LibFpData.fpData m hp).K (LibAccFFPoly.bField (LibFpData.fpData m hp)) (mkL (LibEulerCrit.k m) g))
      (hh : 1 <= (mkL (LibEulerCrit.k m) g).length),
      den Found.Pnp3225.seedE (envFv (LibEulerCrit.k m) g r) =
        LibAccSeedG.seedG (LibAccFFPoly.ffPoly (LibFpData.fpData m hp) (mkL (LibEulerCrit.k m) g) hI hh) e
          (r.get (.s (.s (.s (.s .z))))) (r.get (.s (.s (.s (.s (.s .z)))))) (LibEulerCrit.k m)
  | [], _, _, _, hh => (Nat.not_succ_le_zero 0 hh).elim
  | g0 :: g', hv, hglen, hI, hh =>
    (congrArg (den Found.Pnp3225.seedE) (Found.Pnp3214.decE_ok (envFv (LibEulerCrit.k m) (g0 :: g') r))).symm.trans <|
    Found.Pnp3237.seedE_ff m hp (mkL (LibEulerCrit.k m) (g0 :: g')) hI hh e _ _ g0 g' hv (envFv (LibEulerCrit.k m) (g0 :: g') r)
      hpv rfl
      hglen.symm (hE.trans (Found.Pnp3148.vl_map _ _))
      ((len_vl _ _).symm.trans ((congrArg List.length hv).trans hglen)).symm he rfl rfl

/-- **the front term outputs window 4's seed list over a found irreducible.** -/
theorem front_ok (m : Nat) (hp : LibZp.Prime1 (LibEulerCrit.k m)) (r : Env GI) (e : Nat)
    (hE : r.get .z = vl (LibEulerCrit.k m) (LibLegSum.allZN m)) (hpv : r.get (.s .z) = LibEulerCrit.k m + 1)
    (hn : Nat.le 1 (r.get (.s (.s .z)))) (he : r.get (.s (.s (.s .z))) = e + 1) :
    Exists fun h : List (LibMod.ZN (LibEulerCrit.k m)) =>
    Exists fun hI : ResField.Irr (LibFpData.fpData m hp).K (LibAccFFPoly.bField (LibFpData.fpData m hp)) h =>
    Exists fun hh : 1 <= h.length =>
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
  have hh : 1 <= (mkL (LibEulerCrit.k m) (hvF r).2).length := by
    rw [len_mkL _ _ hglt, hglen]
    exact hn
  refine ⟨mkL (LibEulerCrit.k m) (hvF r).2, hI, hh, ?_⟩
  rw [den_frontT (LibEulerCrit.k m) r hpv]
  exact fin_aux m hp r e hE hpv he (hvF r).2 (vl_mkL _ _ hglt) hglen hI hh

end Found.Pnp3241

#print axioms Found.Pnp3241.allLt_mapV
#print axioms Found.Pnp3241.len_of_memL
#print axioms Found.Pnp3241.len_mkL
#print axioms Found.Pnp3241.fin_aux
#print axioms Found.Pnp3241.front_ok
