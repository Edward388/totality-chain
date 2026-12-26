/-
  T330 piece 3058. found/Pnp3058 -- H67 route (i), MagU piece MU3c-3: list codes and pair codes by programs, in general.
  If a piece program h sends each coded element (enc c (enc x [])) to enc (code of F x) [], then the map program
  followed by NIL is one program (cf_listC) whose output is the VL code of the list of the F x (listC_val). A pair
  piece enc (enc (A z) (B z)) [] is a program when A and B are (cf_pairP), and when A z, B z are the codes of a and b
  it is the piece of the VL pair (pairP_val). Together with Pnp3056 this builds the code of a candidate list
  (answer list, point) from programs for the two parts.
    * eq_map, cf_listC, listC_val, cf_pairP, pairP_val.
  CIC dependence: none.
-/
import found.Pnp3056
namespace Found.Pnp3058
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2963 (V)
open Found.Pnp2965 (cV NIL)
open Found.Pnp2968
open Found.Owf219 (CompF cf_ext)
open Found.Owf274 (cf_cons2)
open Found.Pnp271 (cf_const)
open Found.Pnp1001 (mapR RM catM mapR_val)
open Found.Pnp614 (cList)
open Found.Pnp3054 (cat_code)
open Found.Pnp3056 (cf_appC)

/-- the map program followed by NIL. -/
theorem cf_listC (Dh Cc : List Bool -> Prop) (h : List Bool -> List Bool) (Bh : Found.Pnp3.PE) (ch : CompF Dh h)
    (hd0 : forall c, Cc c -> Dh (enc c (enc [] []))) :
    CompF (RM Dh Cc h Bh) (fun w => mapR h [] w ++ NIL) :=
  cf_appC _ _ NIL (Found.Pnp1001.cf_mapR h [] Dh Cc Bh ch (Found.Owf222.cf_nil _) hd0)

theorem eq_map (h : List Bool -> List Bool) (c : List Bool) (F : List Bool -> V)
    (hF : forall x, h (enc c (enc x [])) = enc (cV (F x)) []) :
    forall xs : List (List Bool), catM (fun x => h (enc c (enc x []))) xs = catM (fun x => enc (cV ((fun v => v) (F x))) []) xs
  | [] => rfl
  | x :: xs => by
    show h (enc c (enc x [])) ++ catM (fun x => h (enc c (enc x []))) xs = enc (cV (F x)) [] ++ _
    rw [hF x, eq_map h c F hF xs]

/-- **the value: the VL code of the list of the F x.** -/
theorem listC_val (h : List Bool -> List Bool) (c : List Bool) (F : List Bool -> V)
    (hF : forall x, h (enc c (enc x [])) = enc (cV (F x)) []) (xs : List (List Bool)) :
    mapR h [] (enc c (enc (cList (fun x => x) xs) [])) ++ NIL = cV (vcL (fun v => v) (xs.map F)) := by
  rw [mapR_val, eq_map h c F hF xs]
  exact cat_code (fun v => v) F xs

/-- the pair piece. -/
theorem cf_pairP (P : List Bool -> Prop) (A B : List Bool -> List Bool) (cA : CompF P A) (cB : CompF P B) :
    CompF P (fun z => enc (enc (A z) (B z)) []) :=
  cf_cons2 P _ _ (cf_cons2 P A B cA cB) (cf_const P [])

theorem pairP_val (a b : V) : enc (enc (cV a) (cV b)) [] = enc (cV (.cons a b)) [] := rfl

end Found.Pnp3058

#print axioms Found.Pnp3058.cf_listC
#print axioms Found.Pnp3058.eq_map
#print axioms Found.Pnp3058.listC_val
#print axioms Found.Pnp3058.cf_pairP
#print axioms Found.Pnp3058.pairP_val
