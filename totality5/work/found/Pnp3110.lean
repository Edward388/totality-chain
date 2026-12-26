/-
  T330 piece 3110. found/Pnp3110 -- H67 route (i), MagU piece MU3c-26b: the point program's law on loop states.
  On a loop state s = st X cR Tl (code of y) the context read by c0S of Pnp3078 is enc (code of y) cR (c0S_st), so
  the reversed point program PtL of Pnp3108 codes the point ptL on every input enc (c0S s) y' (ptL_local). Hence on
  states with the invariant InvP the local point law asked by cf_loopR2L (Pnp3107) holds (hPt_of), and the round
  step of that loop with the decoders of Pnp3078 is Fr2 of Pnp3105 (step_eq), whose rounds Pnp3109 computes.
    * c0S_st, ptL_local, hPt_of, step_eq.
  CIC dependence: none.
-/
import found.Pnp3109
import found.Pnp3107
namespace Found.Pnp3110
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp261 (fET fET_enc)
open Found.Pnp2181 (sET sET_enc)
open Found.Pnp3028 (CT)
open Found.Pnp3033 (roundT)
open Found.Pnp3052 (GR)
open Found.Pnp3069 (st)
open Found.Pnp3075 (InvP)
open Found.Pnp3077 (yaS)
open Found.Pnp3078 (xsS c0S ysS)
open Found.Pnp3102 (usOf2)
open Found.Pnp3105 (Fr2)
open Found.Pnp3108 (ptL PtL PtL_law)

variable {P : Ty}

theorem c0S_st (X cR Tl Y : List Bool) : c0S (st X cR Tl Y) = enc Y cR := by
  show sET (fET (enc (enc X (enc Y cR)) Tl)) = enc Y cR
  rw [fET_enc, sET_enc]

/-- **the point law on a loop state.** -/
theorem ptL_local (Q : List Bool -> List Bool) (pnt : List Bool -> Ty.D P) (hQ : forall y, Q y = cV (vc P (pnt y)))
    (Bd : Ty.D (CT (.list P)) -> Prop) (X cR Tl s : List Bool) (h : InvP Bd X cR Tl s) (y' : List Bool) :
    PtL Q (enc (c0S s) y') = cV (vc (.list P) (ptL pnt (enc (c0S s) y'))) :=
  match h with
  | Exists.intro y hy => by
    rw [hy.1, c0S_st]
    exact PtL_law Q pnt hQ y cR y'

/-- **the local point law of cf_loopR2L on invariant states.** -/
theorem hPt_of (Q : List Bool -> List Bool) (pnt : List Bool -> Ty.D P) (hQ : forall y, Q y = cV (vc P (pnt y)))
    (S : List Bool -> Prop)
    (hI : forall s, S s -> Exists (fun Bd : Ty.D (CT (.list P)) -> Prop => Exists (fun X => Exists (fun cR => Exists (fun Tl =>
      InvP Bd X cR Tl s))))) :
    forall s, S s -> forall y', PtL Q (enc (c0S s) y') = cV (vc (.list P) (ptL pnt (enc (c0S s) y'))) :=
  fun s hs y' => match hI s hs with
    | Exists.intro Bd (Exists.intro X (Exists.intro cR (Exists.intro Tl hi))) => ptL_local Q pnt hQ Bd X cR Tl s hi y'

/-- the round step of cf_loopR2L with the decoders is Fr2. -/
theorem step_eq (qf : List Bool -> List Bool) (pnt : List Bool -> Ty.D P) (s : List Bool) :
    cV (vc (CT (.list P)) (den (roundT (Tm.var (G := GR [] (.list P)) .z) (Tm.var (G := GR [] (.list P)) (.s .z)))
      (Env.cons (yaS (.list P) s) (Env.cons (t := .list (.prod (.list .bool) (.list P)))
        (usOf2 qf (ptL pnt) (c0S s) (xsS s) (ysS s)) Env.nil)))) = Fr2 qf (ptL pnt) s := rfl

end Found.Pnp3110

#print axioms Found.Pnp3110.c0S_st
#print axioms Found.Pnp3110.ptL_local
#print axioms Found.Pnp3110.hPt_of
#print axioms Found.Pnp3110.step_eq
