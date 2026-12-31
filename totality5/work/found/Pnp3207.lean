/-
  T330 piece 3207. found/Pnp3207 -- H67 route (i), MagU piece MU3c-28b-6r12b: the old round loop as one program. When
  the candidate lists of the widened query QF0 and the old query QF agree on every invariant state (us_agree of Pnp3206
  gives this at states whose points have the right length), a loop invariant kept by the old step is kept by the widened
  step, the widened loop of cf_loopG2 (Pnp3192) is one program under NPinP (a theorem hypothesis, never an axiom), and its
  iterates are those of the old loop (iter_agree), so the old loop stepR (Fr2 QF pt) is one program (cf_loopG3).
    * step_agree, cf_loopG3.
  CIC dependence: none.
-/
import found.Pnp3206
namespace Found.Pnp3207
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp3 (PE pe)
open Found.Pnp9 (pow2)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp614 (cList)
open Found.Owf219 (CompF)
open Found.Owf215 (iterL)
open Found.Pnp3028 (CT)
open Found.Pnp3033 (roundT)
open Found.Pnp3052 (GR)
open Found.Pnp3067 (stepR)
open Found.Pnp3075 (InvP)
open Found.Pnp3077 (yaS)
open Found.Pnp3078 (xsS c0S ysS)
open Found.Pnp3102 (usOf2)
open Found.Pnp3105 (Fr2)
open Found.Pnp3166 (QF)
open Found.Pnp3176 (QF0)
open Found.Pnp3192 (TP SSh cf_loopG2)
open Found.Pnp3206 (fr2_agree iter_agree)

theorem step_agree {TT : Ty} (pt : List Bool -> Ty.D TT) (s : List Bool)
    (h : usOf2 QF0 pt (c0S s) (xsS s) (ysS s) = usOf2 QF pt (c0S s) (xsS s) (ysS s)) :
    stepR (Fr2 QF0 pt) s = stepR (Fr2 QF pt) s := by
  unfold stepR
  rw [fr2_agree pt s h]

/-- **the old round loop as one program.** -/
theorem cf_loopG3 (hpN : Found.Pnp3035.NPinP) (R S : List Bool -> Prop) (Pt : List Bool -> List Bool) (pt : List Bool -> Ty.D TP)
    (Bh2 : PE) (hB2 : forall k, 18 <= pe Bh2 k) (cPt : CompF (fun _ => True) Pt)
    (hSS : forall s, S s -> SSh s)
    (hPt : forall s, S s -> forall y, Pt (enc (c0S s) y) = cV (vc TP (pt (enc (c0S s) y))))
    (QW QM QE QK QP : PE)
    (hK : forall s, S s -> (usOf2 QF0 pt (c0S s) (xsS s) (ysS s)).length <= pe QK s.length)
    (hpb : forall s, S s -> forall p, List.Mem p (usOf2 QF0 pt (c0S s) (xsS s) (ysS s)) ->
      p.1.length <= pe QM s.length /\ (cV (vc TP p.2)).length <= pe QP s.length)
    (hW : forall s, S s -> Found.Pnp3051.candW (pe QK s.length) (pe QM s.length) (pe QP s.length) <= pe QW s.length)
    (hy : forall s, S s -> (cV (vc (CT TP) (yaS TP s))).length <= pe QW s.length /\ Nat.le (yaS TP s).1 (pe QM s.length))
    (h8 : forall s, S s -> 8 <= pe QW s.length) (hM : forall s, S s -> 6 * pe QM s.length + 2 <= pe QW s.length)
    (hE : forall s, S s -> (cV (envCode (Env.cons (t := CT TP) (yaS TP s)
      (Env.cons (t := .list (.prod (.list .bool) TP)) (usOf2 QF0 pt (c0S s) (xsS s) (ysS s)) Env.nil)))).length <= pe QE s.length)
    (x0 jf : List Bool -> List Bool) (jl : List Bool -> Nat) (cx : CompF R x0) (cj : CompF R jf)
    (hjn : forall z, R z -> jf z = tr (jl z)) (B : PE) (Inv : List Bool -> List Bool -> Prop)
    (h0 : forall z, R z -> Inv z (x0 z))
    (hs : forall z, R z -> forall s, Inv z s -> Inv z (stepR (Fr2 QF pt) s))
    (hU : forall z, R z -> forall s, Inv z s ->
      usOf2 QF0 pt (c0S s) (xsS s) (ysS s) = usOf2 QF pt (c0S s) (xsS s) (ysS s))
    (hb : forall z, R z -> forall s, Inv z s -> S s /\ s.length <= pe B z.length) :
    CompF R (fun z => iterL (stepR (Fr2 QF pt)) (jl z) (x0 z)) := by
  have hs0 : forall z, R z -> forall s, Inv z s -> Inv z (stepR (Fr2 QF0 pt) s) := fun z hz s h =>
    Eq.mpr (congrArg (Inv z) (step_agree pt s (hU z hz s h))) (hs z hz s h)
  have c := cf_loopG2 hpN R S Pt pt Bh2 hB2 cPt hSS hPt QW QM QE QK QP hK hpb hW hy h8 hM hE x0 jf jl cx cj hjn B Inv h0 hs0 hb
  exact Found.Owf219.cf_ext R _ _ c (fun z hz => (iter_agree (Fr2 QF0 pt) (Fr2 QF pt) (Inv z)
    (fun s h => fr2_agree pt s (hU z hz s h)) (fun s h => hs z hz s h) (jl z) (x0 z) (h0 z hz)).symm)

end Found.Pnp3207

#print axioms Found.Pnp3207.step_agree
#print axioms Found.Pnp3207.cf_loopG3
