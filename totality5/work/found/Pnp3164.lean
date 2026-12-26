/-
  T330 piece 3164. found/Pnp3164 -- H67 route (i), MagU piece MU3c-28b-6n: the answer map on a restricted domain.
  Under NPinP (a theorem hypothesis, never an axiom) HitL composed with a program on a domain D is a bit program on D
  (hit_bfD), so the loop's answer map ansC qf is one program on the lists all of whose query elements lie in D
  (cf_ansCD). For the loop query of Pnp3162 read through dropC the domain is RG after reG after dropC (cf_qfLG), and a
  round input whose context is ctxG hh gs rest with selS gs m the code of a list lies in RG (rg_of).
    * hit_bfD, cf_ansCD, cf_qfLG, rg_of.
  CIC dependence: none.
-/
import found.Pnp3162
import found.Pnp3056
import found.Pnp3111
namespace Found.Pnp3164
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp614 (cList)
open Found.Owf219 (CompF cf_comp cf_mono cf_id)
open Found.Pnp1001 (RM)
open Found.Pnp1010 (BF)
open Found.Pnp3035 (NPinP hit_bf)
open Found.Pnp3056 (ansC KB cf_appC cf_piece)
open Found.Pnp2965 (NIL)
open Found.Pnp3139 (stQ)
open Found.Pnp3147 (QIn)
open Found.Pnp3160 (gR ctxG selS gR_val)
open Found.Pnp3162 (RG cf_qLG)

/-- **HitL after a program on a domain is a bit program there.** -/
theorem hit_bfD (hp : NPinP) (D : List Bool -> Prop) (h : List Bool -> List Bool) (ch : CompF D h) :
    BF D (fun x => Found.Pnp2676.HitL (h x)) :=
  cf_comp D Found.Pnp267.T h (fun x => [Found.Pnp2676.HitL x]) ch
    (hit_bf hp (fun x => x) (cf_id _)) (fun _ _ => True.intro)

/-- **the answer map is one program on lists whose query elements lie in the domain.** -/
theorem cf_ansCD (hp : NPinP) (qf : List Bool -> List Bool) (D Cc : List Bool -> Prop) (cq : CompF D qf) (Bh : Found.Pnp3.PE)
    (hd0 : forall c, Cc c -> D (enc c (enc [] []))) :
    CompF (RM D Cc (fun z => KB (Found.Pnp2676.HitL (qf z))) Bh) (ansC qf) :=
  cf_appC _ _ NIL (Found.Pnp1001.cf_mapR (fun z => KB (Found.Pnp2676.HitL (qf z))) [] D Cc Bh
    (cf_piece D _ (hit_bfD hp D qf cq)) (Found.Owf222.cf_nil _) hd0)

/-- **the loop query read through dropC is one program under NPinP.** -/
theorem cf_qfLG (hp : NPinP) :
    CompF (fun w => RG (Found.Pnp3156.reG (Found.Pnp3111.dropC w))) (Found.Pnp3111.qfL (Found.Pnp3156.qL gR Found.Pnp3160.hR)) :=
  Found.Pnp3111.cf_qfL (Found.Pnp3156.qL gR Found.Pnp3160.hR) (fun z => RG (Found.Pnp3156.reG z)) (cf_qLG hp)

/-- **a round input with the seed table context lies in RG.** -/
theorem rg_of (m n L l hh : Nat) (gs : List (List Bool)) (rest y T : List Bool) (ps : List (List Bool)) (ws : List (List Bool))
    (hm : m < gs.length) (hs : selS gs m = cList (fun x => x) ws)
    (hq : QIn (enc (tr m) (stQ y T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest)))) ps))) :
    RG (enc (tr m) (stQ y T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest)))) ps)) :=
  ⟨hq, ws, (gR_val m n L l hh gs rest y T ps hm).trans hs⟩

end Found.Pnp3164

#print axioms Found.Pnp3164.hit_bfD
#print axioms Found.Pnp3164.cf_ansCD
#print axioms Found.Pnp3164.cf_qfLG
#print axioms Found.Pnp3164.rg_of
