/-
  T330 piece 1062. found/Pnp1062 -- a P_RM decider after a computed map (route (a)-3, toward the
  Karp--Lipton collapse: the check of the second level reads its pieces from the input with
  computed maps and runs the decider of the third-level check on them; with the clocked universal
  acceptance of Pnp263 the composite is a Boolean computed function (BF of Pnp1010), and so in
  P_RM).

  gD D e h x: the clocked universal input for D on h x. bf_dec: if D decides V in time pe e and h
  is computed, x |-> V (h x) is a BF. inP_bf: a BF is in P_RM.
    * gD, cf_gD, cf_accD, val_dec, bf_dec, inP_bf.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1047

namespace Found.Pnp1062

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Owf4 (outBit DecRM InPrm)
open Found.Pnp1010 (BF)
open Found.Pnp263 (accF cf_accF acc_val)
open Found.Pnp267 (T)

def gD (D : List Ins) (e : PE) (h : List Bool -> List Bool) (x : List Bool) : List Bool :=
  enc (tr (pe e (h x).length)) (enc (Found.Pnp238.encP D) (h x))

theorem cf_gD (D : List Ins) (e : PE) (h : List Bool -> List Bool) (ch : CompF T h) : CompF T (gD D e h) :=
  Found.Owf274.cf_cons2 T _ _ (Found.Pnp267.cf_lenpe e h ch)
    (Found.Owf274.cf_cons2 T _ _ (Found.Pnp271.cf_const T (Found.Pnp238.encP D)) ch)

theorem cf_accD (D : List Ins) (e : PE) (h : List Bool -> List Bool) (ch : CompF T h) :
    CompF T (fun x => tr (Found.Owf308.lead (accF (gD D e h x)))) :=
  cf_comp T (fun _ => True) (fun x => accF (gD D e h x)) (fun y => tr (Found.Owf308.lead y))
    (cf_comp T Found.Pnp263.UR2 (gD D e h) accF (cf_gD D e h ch) cf_accF
      (fun _ _ => Exists.intro _ (Exists.intro _ (Exists.intro _ rfl))))
    (Found.Owf308.cf_lead _) (fun _ _ => True.intro)

theorem val_dec (V : List Bool -> Bool) (D : List Ins) (e : PE) (hD : DecRM D e V) (h : List Bool -> List Bool)
    (x : List Bool) : outBit (accF (gD D e h x)) = V (h x) := by
  obtain ⟨N, yy, hN, hr, hin, ho⟩ := hD (h x)
  exact (acc_val D (h x) (pe e (h x).length) N yy hr hin hN).trans ho

theorem bf_dec (V : List Bool -> Bool) (D : List Ins) (e : PE) (hD : DecRM D e V) (h : List Bool -> List Bool)
    (ch : CompF T h) : BF T (fun x => V (h x)) :=
  cf_ext T (fun x => [outBit (accF (gD D e h x))]) (fun x => [V (h x)])
    (Found.Pnp1047.bf_outBit T (fun x => accF (gD D e h x)) (cf_accD D e h ch))
    (fun x _ => congrArg (fun b => [b]) (val_dec V D e hD h x).symm)

theorem inP_bf (b : List Bool -> Bool) (hb : BF T b) : InPrm b :=
  Found.Pnp761.inP_congr _ _ (Found.Pnp262.inP_of_comp (fun x => [b x]) (Found.Owf307.comp_of_cf _ hb))
    (fun x => by cases b x <;> rfl)

end Found.Pnp1062

#print axioms Found.Pnp1062.cf_gD
#print axioms Found.Pnp1062.cf_accD
#print axioms Found.Pnp1062.val_dec
#print axioms Found.Pnp1062.bf_dec
#print axioms Found.Pnp1062.inP_bf
