/-
  T330 piece 3056. found/Pnp3056 -- H67 route (i), MagU piece MU3c-2: the TL code of an answer list by one program.
  A test b (BF) gives the piece enc (code of the truth value b) [] by selecting one of two constants with the bit of b
  (cf_piece). Appending a constant at the end is a program (cf_appC: pair the two parts, then the append program).
  So under NPinP the map program over the seeds, followed by appending NIL, outputs exactly the VL code of the
  answer list mapB (HitL o qf ...) (cf_ansCode, with Pnp3054.cat_bits).
    * KB, piece_val, cf_piece, cf_appC, ansC, cf_ansC, ansC_val.
  CIC dependence: none.
-/
import found.Pnp3054
import found.Pnp1010
import found.Pnp271
import found.Owf274
namespace Found.Pnp3056
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp2963 (V)
open Found.Pnp2965 (cV NIL)
open Found.Pnp2968
open Found.Owf219 (CompF cf_comp cf_ext fE sE fE_enc sE_enc IsE2 cf_app)
open Found.Owf305 (bitv)
open Found.Pnp241 (selE sel_le sel_gt)
open Found.Pnp1010 (BF cf_bit cf_sel)
open Found.Pnp271 (cf_const)
open Found.Owf274 (cf_cons2)
open Found.Pnp1001 (mapR RM catM mapR_val)
open Found.Pnp3037 (mapB)
open Found.Pnp3054 (cat_bits)

/-- the piece of one truth value. -/
def KB (b : Bool) : List Bool := enc (cV (vcB b)) []

theorem piece_val (b : Bool) : selE (KB false) (KB true) (bitv b) 0 = KB b := by
  cases b with
  | false => exact sel_le _ _ 0 0 (Nat.le_refl 0)
  | true => exact sel_gt _ _ 1 0 (Nat.zero_lt_succ 0)

theorem cf_piece (P : List Bool -> Prop) (a : List Bool -> Bool) (ca : BF P a) : CompF P (fun z => KB (a z)) :=
  cf_ext P _ _ (cf_sel P (fun _ => KB false) (fun _ => KB true) (fun z => bitv (a z)) (fun _ => 0)
      (cf_const P _) (cf_const P _) (cf_bit P a ca) (cf_const P (tr 0)))
    (fun z _ => (piece_val (a z)).symm)

/-- append a constant at the end. -/
theorem cf_appC (P : List Bool -> Prop) (f : List Bool -> List Bool) (K : List Bool) (cf : CompF P f) :
    CompF P (fun z => f z ++ K) :=
  cf_ext P _ _ (cf_comp P IsE2 (fun z => enc (f z) (enc K [])) (fun y => fE y ++ fE (sE y))
      (cf_cons2 P f (fun _ => enc K []) cf (cf_const P _)) cf_app (fun z _ => ⟨f z, K, [], rfl⟩))
    (fun z _ => by
      show f z ++ K = fE (enc (f z) (enc K [])) ++ fE (sE (enc (f z) (enc K [])))
      rw [fE_enc, sE_enc, fE_enc])

section

/-- the answer code program: the map over the seeds, then NIL. -/
def ansC (qf : List Bool -> List Bool) (w : List Bool) : List Bool := mapR (fun z => KB (Found.Pnp2676.HitL (qf z))) [] w ++ NIL

theorem cf_ansC (qf : List Bool -> List Bool) (hp : Found.Pnp3035.NPinP) (cq : CompF Found.Pnp267.T qf) (Bh : Found.Pnp3.PE) :
    CompF (RM Found.Pnp267.T (fun _ => True) (fun z => KB (Found.Pnp2676.HitL (qf z))) Bh) (ansC qf) :=
  cf_appC _ _ NIL (Found.Pnp1001.cf_mapR (fun z => KB (Found.Pnp2676.HitL (qf z))) [] Found.Pnp267.T (fun _ => True) Bh
    (cf_piece Found.Pnp267.T _ (Found.Pnp3035.hit_bf hp qf cq)) (Found.Owf222.cf_nil _) (fun _ _ => True.intro))

/-- **the value: the TL code of the answer list.** -/
theorem ansC_val (qf : List Bool -> List Bool) (c : List Bool) (xs : List (List Bool)) :
    ansC qf (enc c (enc (Found.Pnp614.cList (fun x => x) xs) [])) =
      cV (vc (.list .bool) (mapB (fun x => Found.Pnp2676.HitL (qf (enc c (enc x [])))) xs)) := by
  show mapR (fun z => KB (Found.Pnp2676.HitL (qf z))) [] (enc c (enc (Found.Pnp614.cList (fun x => x) xs) [])) ++ NIL = _
  rw [mapR_val]
  exact cat_bits (fun x => Found.Pnp2676.HitL (qf (enc c (enc x [])))) xs
end

end Found.Pnp3056

#print axioms Found.Pnp3056.piece_val
#print axioms Found.Pnp3056.cf_piece
#print axioms Found.Pnp3056.cf_appC
#print axioms Found.Pnp3056.cf_ansC
#print axioms Found.Pnp3056.ansC_val
