/-
  T330 piece 3129. found/Pnp3129 -- H67 route (i), MagU piece MU3c-28b-5b: padding the points by one program. The pair
  map of Pnp3127 takes each point q as enc q (tr (2^|q|)). With the unary length U = tr |T| of the table as the map
  context, padE outputs enc (enc q U) [] for the element enc U (enc q []) (cf_padE, a total program); the list map of
  Pnp1001 applies it to an encoded point list (cf_mapP) and, when |T| = 2^|q| for every point, the value is the encoded
  padded list cList id (padsQ qs) (mapP_val).
    * padE, cf_padE, LenT, cat_pads, cf_mapP, mapP_val.
  CIC dependence: none.
-/
import found.Pnp3127
namespace Found.Pnp3129
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Pnp614 (cList)
open Found.Owf219 (CompF cf_comp cf_mono)
open Found.Owf274 (cf_cons2)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp2181 (sET sET_enc cf_sET)
open Found.Pnp1001 (mapR catM RM cf_mapR mapR_val)
open Found.Pnp3127 (padsQ cf_c)

/-- one point padded by the context. -/
def padE (e : List Bool) : List Bool := enc (enc (fET (sET e)) (fET e)) []

theorem cf_padE : CompF (fun _ => True) padE :=
  cf_cons2 _ _ (fun _ => []) (cf_cons2 _ _ _ (cf_c sET fET cf_sET cf_fET) cf_fET) (Found.Owf222.cf_nil _)

/-- every point has 2^|q| = k. -/
def LenT (k : Nat) : List (List Bool) -> Prop
  | [] => True
  | q :: qs => pow2 q.length = k /\ LenT k qs

theorem cat_pads (k : Nat) : forall qs : List (List Bool), LenT k qs ->
    catM (fun x => padE (enc (tr k) (enc x []))) qs = cList (fun x => x) (padsQ qs)
  | [], _ => rfl
  | q :: qs, h => by
    show padE (enc (tr k) (enc q [])) ++ catM (fun x => padE (enc (tr k) (enc x []))) qs =
      enc (enc q (tr (pow2 q.length))) (cList (fun x => x) (padsQ qs))
    rw [cat_pads k qs h.2, h.1]
    unfold padE
    rw [sET_enc, fET_enc, fET_enc, Found.Owf318.enc_app]

/-- **the padding map is one program.** -/
theorem cf_mapP (Bh : PE) : CompF (RM (fun _ => True) (fun _ => True) padE Bh) (mapR padE []) :=
  cf_mapR padE [] (fun _ => True) (fun _ => True) Bh cf_padE (Found.Owf222.cf_nil _) (fun _ _ => True.intro)

/-- **its value is the padded list.** -/
theorem mapP_val (k : Nat) (qs : List (List Bool)) (h : LenT k qs) :
    mapR padE [] (enc (tr k) (enc (cList (fun x => x) qs) [])) = cList (fun x => x) (padsQ qs) :=
  (mapR_val padE [] (tr k) qs).trans (cat_pads k qs h)

end Found.Pnp3129

#print axioms Found.Pnp3129.cf_padE
#print axioms Found.Pnp3129.cat_pads
#print axioms Found.Pnp3129.cf_mapP
#print axioms Found.Pnp3129.mapP_val
