/-
  T330 piece 2215. found/Pnp2215 -- a verifier computed by an explicit stage list puts the diagonal
  language in SolvLd at an explicit time (4th cell: the algorithm side hAlg of window 4's frame_ew
  needs the time of the verifier, not only its existence).

  If the stages Fs with fuel cf compute f (frun Fs (pe cf |z|) z = some (f z)), the register program
  SP Fs cf decides outBit . f within time spE |Fs| cf (Owf446.comp_rm, Pnp260.dec_of_comp). So a verifier
  f of Ld A B computed this way gives SolvLd A B (pe (spE |Fs| cf)) (solv_of_comp). For the or of two
  verifiers (Pnp2213 orVc) the condition is soundness of both and completeness of one, with a witness
  one bit shorter (solv_or, via Pnp2206.or_iff and Pnp2213.orVc_orV).
    * solv_of_comp, solv_or.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2212
import found.Pnp2213

namespace Found.Pnp2215

set_option autoImplicit false

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins)
open Found.Pnp4 (enc)
open Found.Owf4 (outBit)
open Found.Owf125 (frun)
open Found.Pnp268 (Ld)
open Found.Pnp2212 (SolvLd)

/-- A verifier of Ld A B computed by the stages Fs with fuel cf: Ld A B is in SolvLd at time spE |Fs| cf. -/
theorem solv_of_comp (A B : PE) (f : List Bool -> List Bool) (Fs : List (List Ins)) (cf : PE)
    (hF : forall z, frun Fs (pe cf z.length) z = some (f z))
    (hL : forall x, Ld A B x = true <-> Exists fun w : List Bool => w.length <= pe B x.length /\
      outBit (f (enc x w)) = true) :
    SolvLd A B (pe (Found.Owf446.spE Fs.length cf)) :=
  Exists.intro (Found.Owf446.SP Fs cf) (Exists.intro (Found.Owf446.spE Fs.length cf)
    (Exists.intro (fun x => outBit (f x)) (And.intro (fun _ => Nat.le_refl _) (And.intro
      (Found.Pnp260.dec_of_comp _ _ f (Found.Owf446.comp_rm Fs cf f hF)) hL))))

/-- The or of two verifiers, computed by the stages Fs with fuel cf, puts Ld A B in SolvLd at time
spE |Fs| cf when both are sound and on each yes input one accepts a witness one bit shorter. -/
theorem solv_or (A B : PE) (V1 V2 : List Bool -> List Bool) (Fs : List (List Ins)) (cf : PE)
    (hF : forall z, frun Fs (pe cf z.length) z = some (Found.Pnp2213.orVc V1 V2 z))
    (S1 : forall x w, outBit (V1 (enc x w)) = true -> Ld A B x = true)
    (S2 : forall x w, outBit (V2 (enc x w)) = true -> Ld A B x = true)
    (C : forall x, Ld A B x = true ->
      Or (Exists fun w : List Bool => w.length + 1 <= pe B x.length /\ outBit (V1 (enc x w)) = true)
         (Exists fun w : List Bool => w.length + 1 <= pe B x.length /\ outBit (V2 (enc x w)) = true)) :
    SolvLd A B (pe (Found.Owf446.spE Fs.length cf)) :=
  solv_of_comp A B (Found.Pnp2213.orVc V1 V2) Fs cf hF (fun x =>
    have h := Found.Pnp2206.or_iff (fun z => outBit (V1 z)) (fun z => outBit (V2 z)) (Ld A B x = true) x
      (pe B x.length) (S1 x) (S2 x) (C x)
    Iff.intro
      (fun hx => match h.1 hx with
        | Exists.intro w hw => Exists.intro w (And.intro hw.1 (by rw [Found.Pnp2213.orVc_orV]; exact hw.2)))
      (fun hw => match hw with
        | Exists.intro w hw' => h.2 (Exists.intro w (And.intro hw'.1 (by
            rw [<- Found.Pnp2213.orVc_orV]; exact hw'.2)))))

end Found.Pnp2215

#print axioms Found.Pnp2215.solv_of_comp
#print axioms Found.Pnp2215.solv_or
