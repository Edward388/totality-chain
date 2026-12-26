/-
  T330 piece 3185. found/Pnp3185 -- H67 route (i), MagU piece MU3c-28b-6r8: the wider loop without the list-map
  hypothesis. LoopSh M c0 xs ys says the seeds xs are seedL tr M and the context c0 is a loop value with the seed
  table context, with the side conditions of Pnp3180.hR_state. Under LoopSh and the pair bounds, every loop state
  satisfies the list-map condition with the candidate bound BhE QM QP (hR_sh, from hR_state and hl_state). So
  cf_loopG1 is cf_loopG0 (Pnp3176) with Bh = BhE QM QP and the hypothesis hR replaced by LoopSh at loop states.
    * LoopSh, hR_sh, cf_loopG1.
  CIC dependence: none.
-/
import found.Pnp3184
namespace Found.Pnp3185
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp3 (PE pe)
open Found.Pnp9 (pow2)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp614 (cList)
open Found.Owf219 (CompF)
open Found.Pnp1001 (RM)
open Found.Pnp3028 (CT)
open Found.Pnp3060 (inner)
open Found.Pnp3101 (candP2)
open Found.Pnp3102 (usOf2)
open Found.Pnp3108 (revL)
open Found.Pnp3112 (seedL)
open Found.Pnp3160 (ctxG selS)
open Found.Pnp3176 (QF0 DG0)
open Found.Pnp3178 (Cc2P CcP)
open Found.Pnp3184 (BhE hl_state)
open Found.Pnp3033 (roundT)
open Found.Pnp3052 (GR)
open Found.Pnp3176 (cf_loopG0)
open Found.Owf215 (iterL)
open Found.Pnp3067 (stepR)
open Found.Pnp3075 (InvP)
open Found.Pnp3077 (yaS)

variable {T : Ty}

/-- the shape of a loop state: seeds, a loop value context and the length conditions. -/
def LoopSh (M : Nat) (c0 : List Bool) (xs ys : List (List Bool)) : Prop :=
  Exists fun yst : Ty.D (CT (.list (.list .bool))) => Exists fun ps : List (List Bool) => Exists fun T : List Bool =>
  Exists fun n : Nat => Exists fun L : Nat => Exists fun l : Nat => Exists fun hh : Nat =>
  Exists fun gs : List (List Bool) => Exists fun rest : List Bool =>
    xs = seedL tr M /\
    c0 = enc (cV (vc (CT (.list (.list .bool))) yst)) (enc T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest))))) /\
    yst.2 = revL ps /\ M <= gs.length /\ 0 < gs.length /\
    (forall m, m < gs.length -> Exists fun ws : List (List Bool) => selS gs m = cList (fun x => x) ws) /\
    (forall q, List.Mem q ps -> pow2 q.length = T.length) /\
    (forall y, y ∈ ys -> y.length = 0 \/ pow2 y.length = T.length)

/-- **the list-map condition at a loop state of the right shape.** -/
theorem hR_sh (Pt : List Bool -> List Bool) (pt2 : List Bool -> Ty.D T) (Bh2 : PE)
    (hB2 : forall k, 18 <= pe Bh2 k) (QM QP : PE) (M : Nat) (c0 : List Bool) (xs ys : List (List Bool))
    (hsh : LoopSh M c0 xs ys) (hPt : forall y, Pt (enc c0 y) = cV (vc T (pt2 (enc c0 y))))
    (hpb : forall p, List.Mem p (usOf2 QF0 pt2 c0 xs ys) ->
      p.1.length <= pe QM (enc (enc (cList (fun x => x) xs) c0) (enc (cList (fun x => x) ys) [])).length /\
      (cV (vc T p.2)).length <= pe QP (enc (enc (cList (fun x => x) xs) c0) (enc (cList (fun x => x) ys) [])).length) :
    RM (fun w => DG0 Cc2P Bh2 (inner w)) CcP (candP2 QF0 Pt) (BhE QM QP)
      (enc (enc (cList (fun x => x) xs) c0) (enc (cList (fun x => x) ys) [])) := by
  have ⟨yst, ps, T, n, L, l, hh, gs, rest, ex, ec, hy, hMg, hg0, hsel, hps, hys⟩ := hsh
  have hl := hl_state QF0 Pt pt2 c0 xs ys hPt QM QP _ hpb
  subst ex; subst ec
  exact Found.Pnp3180.hR_state yst ps hy T n L l hh M gs rest hMg hg0 hsel hps ys hys Pt (BhE QM QP) Bh2 hB2 hl

/-- **the list-map condition at a loop state given by an equation.** -/
theorem hR_shw (Pt : List Bool -> List Bool) (pt2 : List Bool -> Ty.D T) (Bh2 : PE)
    (hB2 : forall k, 18 <= pe Bh2 k) (QM QP : PE) (M : Nat) (c0 : List Bool) (xs ys : List (List Bool)) (w : List Bool)
    (hw : w = enc (enc (cList (fun x => x) xs) c0) (enc (cList (fun x => x) ys) []))
    (hsh : LoopSh M c0 xs ys) (hPt : forall y, Pt (enc c0 y) = cV (vc T (pt2 (enc c0 y))))
    (hpb : forall p, List.Mem p (usOf2 QF0 pt2 c0 xs ys) -> p.1.length <= pe QM w.length /\ (cV (vc T p.2)).length <= pe QP w.length) :
    RM (fun w => DG0 Cc2P Bh2 (inner w)) CcP (candP2 QF0 Pt) (BhE QM QP) w := by
  subst hw
  exact hR_sh Pt pt2 Bh2 hB2 QM QP M c0 xs ys hsh hPt hpb

/-- **the wider loop without the list-map hypothesis.** -/
theorem cf_loopG1 (hpN : Found.Pnp3035.NPinP) (R S : List Bool -> Prop) (Pt : List Bool -> List Bool) (pt : List Bool -> Ty.D T)
    (Bh2 : PE) (hB2 : forall k, 18 <= pe Bh2 k) (cPt : CompF (fun _ => True) Pt)
    (c0 : List Bool -> List Bool) (hPt : forall s, S s -> forall y, Pt (enc (c0 s) y) = cV (vc T (pt (enc (c0 s) y))))
    (xs ys : List Bool -> List (List Bool))
    (hz : forall s, S s -> s = enc (enc (cList (fun x => x) (xs s)) (c0 s)) (enc (cList (fun x => x) (ys s)) []))
    (Msh : List Bool -> Nat) (hsh : forall s, S s -> LoopSh (Msh s) (c0 s) (xs s) (ys s))
    (hI : forall s, S s -> Exists (fun Bd : Ty.D (CT T) -> Prop => Exists (fun X => Exists (fun cR => Exists (fun Tl =>
      InvP Bd X cR Tl s)))))
    (QW QM QE QK QP : PE)
    (hK : forall s, S s -> (usOf2 QF0 pt (c0 s) (xs s) (ys s)).length <= pe QK s.length)
    (hpb : forall s, S s -> forall p, List.Mem p (usOf2 QF0 pt (c0 s) (xs s) (ys s)) ->
      p.1.length <= pe QM s.length /\ (cV (vc T p.2)).length <= pe QP s.length)
    (hW : forall s, S s -> Found.Pnp3051.candW (pe QK s.length) (pe QM s.length) (pe QP s.length) <= pe QW s.length)
    (hy : forall s, S s -> (cV (vc (CT T) (yaS T s))).length <= pe QW s.length /\ Nat.le (yaS T s).1 (pe QM s.length))
    (h8 : forall s, S s -> 8 <= pe QW s.length) (hM : forall s, S s -> 6 * pe QM s.length + 2 <= pe QW s.length)
    (hE : forall s, S s -> (cV (envCode (Env.cons (t := CT T) (yaS T s)
      (Env.cons (t := .list (.prod (.list .bool) T)) (usOf2 QF0 pt (c0 s) (xs s) (ys s)) Env.nil)))).length <= pe QE s.length)
    (x0 jf : List Bool -> List Bool) (jl : List Bool -> Nat) (cx : CompF R x0) (cj : CompF R jf)
    (hjn : forall z, R z -> jf z = tr (jl z)) (B : PE) (Inv : List Bool -> List Bool -> Prop)
    (h0 : forall z, R z -> Inv z (x0 z))
    (hs : forall z, R z -> forall s, Inv z s -> Inv z (stepR (fun s => cV (vc (CT T) (den (roundT (Tm.var (G := GR [] T) .z) (Tm.var (G := GR [] T) (.s .z)))
      (Env.cons (yaS T s) (Env.cons (t := .list (.prod (.list .bool) T)) (usOf2 QF0 pt (c0 s) (xs s) (ys s)) Env.nil))))) s))
    (hb : forall z, R z -> forall s, Inv z s -> S s /\ s.length <= pe B z.length) :
    CompF R (fun z => iterL (stepR (fun s => cV (vc (CT T) (den (roundT (Tm.var (G := GR [] T) .z) (Tm.var (G := GR [] T) (.s .z)))
      (Env.cons (yaS T s) (Env.cons (t := .list (.prod (.list .bool) T)) (usOf2 QF0 pt (c0 s) (xs s) (ys s)) Env.nil)))))) (jl z) (x0 z)) :=
  cf_loopG0 hpN R S Pt pt CcP Cc2P (BhE QM QP) Bh2 (fun c h => Found.Pnp3178.hd02_of c h) cPt
    (fun c h => Found.Pnp3178.hd0_of Bh2 hB2 c h) c0 hPt xs ys hz
    (fun s hs => hR_shw Pt pt Bh2 hB2 QM QP (Msh s) (c0 s) (xs s) (ys s) s (hz s hs) (hsh s hs) (hPt s hs) (hpb s hs))
    hI QW QM QE QK QP hK hpb hW hy h8 hM hE x0 jf jl cx cj hjn B Inv h0 hs hb

end Found.Pnp3185

#print axioms Found.Pnp3185.hR_sh
#print axioms Found.Pnp3185.hR_shw
#print axioms Found.Pnp3185.cf_loopG1
