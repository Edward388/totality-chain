/-
  T330 piece 3054. found/Pnp3054 -- H67 route (i), MagU piece MU3c-1: answer lists from the map program become TL
  values. The map program of Pnp1001 outputs the concatenation catM of its pieces. If each piece is enc (code of v) [],
  the concatenation followed by the empty code NIL is exactly the VL code of the list of the v's (cat_code): a piece
  enc a [] followed by w is enc a w (enc_nil_app). So an answer list computed by the map program, plus a final NIL,
  is the code of a TL list value (cat_bits).
    * enc_nil_app, cat_code, cat_bits.
  CIC dependence: none.
-/
import found.Pnp3037
import found.Pnp3052
namespace Found.Pnp3054
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2963 (V)
open Found.Pnp2965 (cV NIL)
open Found.Pnp2968
open Found.Owf140 (app_assoc')
open Found.Pnp1001 (catM)
open Found.Pnp3037 (mapB)

theorem enc_nil_app (a w : List Bool) : enc a [] ++ w = enc a w :=
  app_assoc' (Found.Pnp4.dbl a) [true, true] w

/-- **concatenated pieces are a list code.** -/
theorem cat_code {A : Type} (f : A -> V) (g : List Bool -> A) :
    forall xs : List (List Bool), catM (fun x => enc (cV (f (g x))) []) xs ++ NIL = cV (vcL f (xs.map g))
  | [] => rfl
  | x :: xs => by
    show (enc (cV (f (g x))) [] ++ catM (fun x => enc (cV (f (g x))) []) xs) ++ NIL = enc (cV (f (g x))) (cV (vcL f (xs.map g)))
    rw [app_assoc', cat_code f g xs, enc_nil_app]

theorem map_mapB (h : List Bool -> Bool) : forall xs : List (List Bool), xs.map h = mapB h xs
  | [] => rfl
  | x :: xs => congrArg (h x :: ·) (map_mapB h xs)

/-- **answer bits as a TL list value.** -/
theorem cat_bits (h : List Bool -> Bool) (xs : List (List Bool)) :
    catM (fun x => enc (cV (vcB (h x))) []) xs ++ NIL = cV (vc (.list .bool) (mapB h xs)) :=
  (cat_code vcB h xs).trans (congrArg (fun l => cV (vcL vcB l)) (map_mapB h xs))

end Found.Pnp3054

#print axioms Found.Pnp3054.enc_nil_app
#print axioms Found.Pnp3054.cat_code
#print axioms Found.Pnp3054.map_mapB
#print axioms Found.Pnp3054.cat_bits
