/-
  T330 piece 3210. found/Pnp3210 -- H67 route (i), MagU piece MU3c-28b-6r13a: the old loop step keeps the state
  description SShP (Pnp3208). With the point map ptL of the identity, a candidate y' puts y' in front of the current point
  list (ptL_cons), so the round's output is the current value or a candidate's list with one more point from the
  candidate list (out_bd); when every candidate has the right length 2^|y'| = |T|, all points of the output still have it.
  Hence one step of the old loop stepR (Fr2 QF (ptL id)) keeps SShP (sshP_step), and so does every iterate (sshP_iter).
    * BdT, ptL_cons, out_bd, sshP_step, sshP_iter.
  CIC dependence: none.
-/
import found.Pnp3208
import found.Pnp3073
import found.Pnp3082
namespace Found.Pnp3210
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp9 (pow2)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Owf215 (iterL)
open Found.Pnp261 (fET fET_enc)
open Found.Pnp2181 (sET sET_enc)
open Found.Pnp614 (cList)
open Found.Pnp2636 (amin amin_mem)
open Found.Pnp2643 (mem_app_inv)
open Found.Pnp3028 (CT)
open Found.Pnp3030 (mapC)
open Found.Pnp3033 (roundT den_roundT)
open Found.Pnp3067 (stepR)
open Found.Pnp3069 (st)
open Found.Pnp3073 (mapC_inv)
open Found.Pnp3075 (InvP inv_step)
open Found.Pnp3076 (decC decC_ok)
open Found.Pnp3082 (mem_map_inv)
open Found.Pnp3102 (usOf2)
open Found.Pnp3105 (Fr2 outR2 F_at2)
open Found.Pnp3108 (revL ptL)
open Found.Pnp3112 (seedL)
open Found.Pnp3160 (ctxG selS)
open Found.Pnp3166 (QF)
open Found.Pnp3192 (TP)
open Found.Pnp3208 (SShP)

/-- all points of a state value have the right length. -/
def BdT (T : List Bool) (y : Ty.D (CT TP)) : Prop := forall q, List.Mem q (revL y.2) -> pow2 q.length = T.length

/-- **a candidate's point list is the candidate in front of the current list.** -/
theorem ptL_cons (y : Ty.D (CT TP)) (cR y' : List Bool) :
    ptL (P := .list .bool) (fun z => z) (enc (enc (cV (vc (CT TP) y)) cR) y') = (y' :: y.2 : List (List Bool)) := by
  unfold ptL
  rw [sET_enc, fET_enc, fET_enc, decC_ok]
  rfl

/-- **the round's output keeps the length condition.** -/
theorem out_bd (qf : List Bool -> List Bool) (T : List Bool) (xs ys : List (List Bool)) (cR : List Bool)
    (hys : forall y', List.Mem y' ys -> pow2 y'.length = T.length) (y : Ty.D (CT TP)) (hy : BdT T y) :
    BdT T (outR2 qf (ptL (P := .list .bool) (fun z => z)) xs ys cR y) := by
  have e : outR2 qf (ptL (P := .list .bool) (fun z => z)) xs ys cR y =
      amin (fun p : Nat × Ty.D TP => p.1) y
        (mapC (usOf2 qf (ptL (P := .list .bool) (fun z => z)) (enc (cV (vc (CT TP) y)) cR) xs ys)) :=
    den_roundT _ _ _
  rw [e]
  generalize hu : usOf2 qf (ptL (P := .list .bool) (fun z => z)) (enc (cV (vc (CT TP) y)) cR) xs ys = u
  cases hm : mapC u with
  | nil => exact hy
  | cons c cs =>
    have hmem := amin_mem (fun p : Nat × Ty.D TP => p.1) y (c :: cs) (fun h => nomatch h)
    generalize amin (fun p : Nat × Ty.D TP => p.1) y (c :: cs) = o at hmem ⊢
    rw [← hm] at hmem
    have ⟨a, q, hq, eo⟩ := mapC_inv o u hmem
    subst eo
    rw [← hu] at hq
    have ⟨y', hy', ey⟩ := mem_map_inv _ (a, q) ys hq
    have eq : q = (y' :: y.2 : List (List Bool)) :=
      (congrArg Prod.snd ey).symm.trans (ptL_cons y cR y')
    intro r hr
    have e2 : revL q = List.append (revL (y.2 : List (List Bool))) [y'] := by rw [eq]; rfl
    have hr' : List.Mem r (List.append (revL (y.2 : List (List Bool))) [y']) := e2 ▸ hr
    cases mem_app_inv r (revL (y.2 : List (List Bool))) [y'] hr' with
    | inl h1 => exact hy r h1
    | inr h2 =>
      cases h2 with
      | head _ => exact hys y' hy'
      | tail _ h3 => exact nomatch h3

/-- **one step of the old loop keeps SShP.** -/
theorem sshP_step (s : List Bool) (h : SShP s) : SShP (stepR (Fr2 QF (ptL (P := .list .bool) (fun z => z))) s) :=
  match h with
  | ⟨M, T, n, L, l, hh, gs, rest, ys, _, hMg, hg0, hsel, hys, hBd, hinv⟩ =>
    have hinv' : InvP (BdT T) (cList (fun x => x) (seedL tr M))
        (enc T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest))))) (enc (cList (fun x => x) ys) []) s :=
      match hinv with
      | ⟨y, e, hb⟩ => ⟨y, e, hBd y hb⟩
    ⟨M, T, n, L, l, hh, gs, rest, ys, BdT T, hMg, hg0, hsel, hys, fun _ h => h,
      inv_step (BdT T) _ _ _ (Fr2 QF (ptL (P := .list .bool) (fun z => z)))
        (outR2 QF (ptL (P := .list .bool) (fun z => z)) (seedL tr M) ys
          (enc T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest))))))
        (fun y _ => F_at2 QF _ (seedL tr M) ys _ y)
        (fun y hy => out_bd QF T (seedL tr M) ys _ hys y hy) s hinv'⟩

/-- **every iterate of the old loop keeps SShP.** -/
theorem sshP_iter : forall (j : Nat) (s : List Bool), SShP s ->
    SShP (iterL (stepR (Fr2 QF (ptL (P := .list .bool) (fun z => z)))) j s)
  | 0, _, h => h
  | j + 1, s, h => sshP_iter j _ (sshP_step s h)

end Found.Pnp3210

#print axioms Found.Pnp3210.ptL_cons
#print axioms Found.Pnp3210.out_bd
#print axioms Found.Pnp3210.sshP_step
#print axioms Found.Pnp3210.sshP_iter
