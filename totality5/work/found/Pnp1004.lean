/-
  T330 piece 1004. found/Pnp1004 -- the table tabZ is computed (route (a)-3, toward V0c in P_RM:
  tabZ m d of Pnp989 is the concatenation over allBits m of the one-bit lists [cvpZ (enc y d)];
  the list code of allBits m is computed from m (Pnp998), the circuit value test on every string
  (Pnp968), and the concatenating map (Pnp1001) puts them together).

  hZ w: the one-bit list of cvpZ on the pair read from w. cat_one: catM of one-bit lists is the
  list of the bits. hZ_enc, tabZ_mapR: tabZ m d is mapR hZ [] on enc d (enc (cList allBits m) []).
  cf_hZ: hZ is computed on pairs. cf_tabZ: if m is computed in unary, d is computed and
  pow2 m * (m + m + 2) is at most pe B of the input length, then tabZ m d is computed.
    * hZ; cat_one, hZ_enc, map_eq, tabZ_mapR, cf_hZ, cf_tabZ.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1001
import found.Pnp998
import found.Pnp989

namespace Found.Pnp1004

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono IsE IsE2 fE sE cf_fst fE_enc sE_enc cf_pair)
open Found.Pnp614 (cList)
open Found.Pnp968 (cvpZ)
open Found.Pnp1001 (catM mapR)

def hZ (w : List Bool) : List Bool := [cvpZ (enc (fE (sE w)) (fE w))]

theorem cat_one (g : List Bool -> Bool) : forall l : List (List Bool), catM (fun x => [g x]) l = l.map g
  | [] => rfl
  | x :: l => by
    show g x :: catM (fun x => [g x]) l = g x :: l.map g
    rw [cat_one g l]

theorem hZ_enc (d x : List Bool) : hZ (enc d (enc x [])) = [cvpZ (enc x d)] := by
  show [cvpZ (enc (fE (sE (enc d (enc x [])))) (fE (enc d (enc x []))))] = _
  rw [sE_enc, fE_enc, fE_enc]

theorem map_eq (d : List Bool) : forall l : List (List Bool),
    catM (fun x => hZ (enc d (enc x []))) l = catM (fun x => [cvpZ (enc x d)]) l
  | [] => rfl
  | x :: l => by
    show hZ (enc d (enc x [])) ++ catM (fun x => hZ (enc d (enc x []))) l = [cvpZ (enc x d)] ++ catM (fun x => [cvpZ (enc x d)]) l
    rw [hZ_enc, map_eq d l]

theorem tabZ_mapR (m : Nat) (d : List Bool) :
    Found.Pnp989.tabZ m d = mapR hZ [] (enc d (enc (cList (fun x => x) (allBits m)) [])) := by
  rw [Found.Pnp1001.mapR_val, map_eq, cat_one]
  rfl

theorem cf_hZ : CompF IsE2 hZ :=
  cf_comp IsE2 (fun _ => True) (fun w => enc (fE (sE w)) (fE w)) (fun z => [cvpZ z])
    (Found.Owf274.cf_cons2 IsE2 _ _ Found.Owf221.cf_snd
      (cf_mono IsE IsE2 fE cf_fst (fun z h => by obtain ⟨a, b, r, e⟩ := h; exact ⟨a, _, e⟩)))
    Found.Pnp968.cf_cvp (fun _ _ => True.intro)

theorem cf_tabZ (R : List Bool -> Prop) (m : List Bool -> Nat) (d : List Bool -> List Bool)
    (cm : CompF R (fun z => tr (m z))) (cd : CompF R d) (B : PE)
    (hb : forall z, R z -> pow2 (m z) * (m z + m z + 2) <= pe B z.length) :
    CompF R (fun z => Found.Pnp989.tabZ (m z) (d z)) := by
  have cI : CompF R (fun z => enc (d z) (enc (cList (fun x => x) (allBits (m z))) [])) :=
    cf_pair R d _ cd (Found.Pnp998.cf_allC R m cm B hb)
  have c := cf_comp R (Found.Pnp1001.RM IsE2 (fun _ => True) hZ (.c 1)) _ (mapR hZ []) cI
    (Found.Pnp1001.cf_mapR hZ [] IsE2 (fun _ => True) (.c 1) cf_hZ (Found.Owf222.cf_nil _) (fun c _ => ⟨c, [], [], rfl⟩))
    (fun z _ => ⟨d z, allBits (m z), rfl, True.intro, fun x _ => ⟨d z, x, [], rfl⟩, fun x _ => by
      rw [hZ_enc]
      exact Nat.le_refl 1⟩)
  exact cf_ext R _ _ c (fun z _ => tabZ_mapR (m z) (d z))

end Found.Pnp1004

#print axioms Found.Pnp1004.cat_one
#print axioms Found.Pnp1004.hZ_enc
#print axioms Found.Pnp1004.map_eq
#print axioms Found.Pnp1004.tabZ_mapR
#print axioms Found.Pnp1004.cf_hZ
#print axioms Found.Pnp1004.cf_tabZ
