/-
  T330 piece 2611. found/Pnp2611 -- H67 path (i), piece K1b-1: the values of a coded circuit on a given list of
  strings are computed.
  Succinct-MCSP (OPS 2018, original checked) asks for a circuit that agrees with the pairs (x_i, b_i) of the input.
  Its verifier must evaluate the witness circuit on every x_i. Pnp1004 did this over allBits m; here the list comes
  from the input: if the description d and the list code cList id xs are computed, then the bits
  cvpZ (enc y d) over y in xs are computed (cf_tabL, through Pnp1001.mapR). On a NAND gate list C (Pnp2609.toC)
  the bit at y with |y| = n is wire o of runN y C (cvp_toC), so the list is the column of C on xs (tabL_toC).
    * tabL_mapR, cf_tabL, cvp_toC, tabL_toC.
  CIC dependence: none.
-/
import found.Pnp1004
import found.Pnp2522
import found.Pnp2609
namespace Found.Pnp2611
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Owf219 (CompF cf_comp cf_ext IsE2 cf_pair)
open Found.Pnp614 (cList)
open Found.Pnp968 (cvpZ)
open Found.Pnp1001 (catM mapR)
open Found.Pnp1004 (hZ hZ_enc map_eq cat_one cf_hZ)
open Found.Pnp679 (rdW)
open Found.Pnp2512 (NG runN)

theorem tabL_mapR (d : List Bool) (xs : List (List Bool)) :
    xs.map (fun y => cvpZ (enc y d)) = mapR hZ [] (enc d (enc (cList (fun x => x) xs) [])) := by
  rw [Found.Pnp1001.mapR_val, map_eq, cat_one]

/-- **The circuit values over a list given by its code are computed.** -/
theorem cf_tabL (R : List Bool -> Prop) (d : List Bool -> List Bool) (xs : List Bool -> List (List Bool))
    (cd : CompF R d) (cx : CompF R (fun z => cList (fun x => x) (xs z))) :
    CompF R (fun z => (xs z).map (fun y => cvpZ (enc y (d z)))) := by
  have cI : CompF R (fun z => enc (d z) (enc (cList (fun x => x) (xs z)) [])) := cf_pair R d _ cd cx
  have c := cf_comp R (Found.Pnp1001.RM IsE2 (fun _ => True) hZ (.c 1)) _ (mapR hZ []) cI
    (Found.Pnp1001.cf_mapR hZ [] IsE2 (fun _ => True) (.c 1) cf_hZ (Found.Owf222.cf_nil _) (fun c _ => ⟨c, [], [], rfl⟩))
    (fun z _ => ⟨d z, xs z, rfl, True.intro, fun x _ => ⟨d z, x, [], rfl⟩, fun x _ => by
      rw [hZ_enc]
      exact Nat.le_refl 1⟩)
  exact cf_ext R _ _ c (fun z _ => tabL_mapR (d z) (xs z))

/-- On the description of a NAND gate list, the circuit value is the wire of runN. -/
theorem cvp_toC (C : List NG) (o : Nat) (y : List Bool) :
    cvpZ (enc y (Found.Pnp760.encD (Found.Pnp2609.toC y.length C) o)) = rdW (runN y C) o := by
  rw [Found.Pnp2522.cvp_asg, Found.Pnp2609.eval_toC]

/-- **The column of a NAND gate list on a list of strings of length n.** -/
theorem tabL_toC (n : Nat) (C : List NG) (o : Nat) : forall xs : List (List Bool), (forall y, List.Mem y xs -> y.length = n) ->
    xs.map (fun y => cvpZ (enc y (Found.Pnp760.encD (Found.Pnp2609.toC n C) o))) = xs.map (fun y => rdW (runN y C) o)
  | [], _ => rfl
  | y :: xs, h => by
    show cvpZ (enc y (Found.Pnp760.encD (Found.Pnp2609.toC n C) o)) :: _ = rdW (runN y C) o :: _
    have hy := h y (List.Mem.head _)
    rw [tabL_toC n C o xs (fun y' h' => h y' (List.Mem.tail _ h')), <- hy, cvp_toC]

end Found.Pnp2611

#print axioms Found.Pnp2611.tabL_mapR
#print axioms Found.Pnp2611.cf_tabL
#print axioms Found.Pnp2611.cvp_toC
#print axioms Found.Pnp2611.tabL_toC
