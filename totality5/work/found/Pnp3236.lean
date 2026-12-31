/-
  T330 piece 3236. found/Pnp3236 -- H67 route (i), MagU piece MU3c-28b-6r16d: the step-indexed loop invariant made concrete.
  A state of the loop is st X cR Tl (cV y) with X = cList xs and Tl = enc (cList ys) []; one step only replaces the point
  y by outR2 (shape_step, F_at2), and the point code grows by at most D = 12|xs| + 36 Y + 12 per step (out_grow). So the
  invariant "SShP s, s has this shape, and the point code after i steps is at most c0 + i D" (InvS) holds at the start,
  is kept below jl z, and bounds the state length by |st X cR Tl []| + 4 (c0 + jl z D) (st_len). cf_loopG7 is cf_loopG6T
  with h0, hs, hb discharged; the only size assumption left is this one inequality (hB).
    * ar_st, st_len, step_shape, InvS, ar_grow, invS_step, invS_len, cf_loopG7.
  CIC dependence: none.
-/
import found.Pnp3235
import found.Pnp3226
namespace Found.Pnp3236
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
open Found.Pnp3069 (st)
open Found.Pnp3075 (InvP)
open Found.Pnp3077 (yaS)
open Found.Pnp3078 (xsS c0S ysS)
open Found.Pnp3102 (usOf2)
open Found.Pnp3105 (Fr2)
open Found.Pnp3108 (revL ptL)
open Found.Pnp3112 (seedL)
open Found.Pnp3160 (ctxG selS)
open Found.Pnp3166 (QF)
open Found.Pnp3176 (QF0)
open Found.Pnp3192 (TP SSh)
open Found.Pnp3208 (SShP)
open Found.Pnp3210 (BdT)
open Found.Pnp3213 (cf_loopG5)
open Found.Pnp3224
open Found.Pnp3105 (outR2)

theorem ar_st (x y c t : Nat) :
    (x + x + 2 + (y + y + 2 + c)) + (x + x + 2 + (y + y + 2 + c)) + 2 + t =
      ((x + x + 2 + (0 + 0 + 2 + c)) + (x + x + 2 + (0 + 0 + 2 + c)) + 2 + t) + 4 * y := by lib_nat

/-- the state length is linear in the point code. -/
theorem st_len (X cR Tl Y : List Bool) : (st X cR Tl Y).length = (st X cR Tl []).length + 4 * Y.length := by
  show (enc (enc X (enc Y cR)) Tl).length = (enc (enc X (enc [] cR)) Tl).length + 4 * Y.length
  rw [Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf140.enc_len,
    Found.Owf140.enc_len]
  exact ar_st X.length Y.length cR.length Tl.length

/-- one step replaces the point by outR2. -/
theorem step_shape (xs ys : List (List Bool)) (cR : List Bool) (y : Ty.D (CT TP)) :
    stepR (Fr2 QF (ptL (P := .list .bool) (fun z => z))) (st (cList (fun x => x) xs) cR (enc (cList (fun x => x) ys) []) (cV (vc (CT TP) y))) =
      st (cList (fun x => x) xs) cR (enc (cList (fun x => x) ys) [])
        (cV (vc (CT TP) (outR2 QF (ptL (P := .list .bool) (fun z => z)) xs ys cR y))) := by
  rw [Found.Pnp3071.shape_step, Found.Pnp3105.F_at2]

/-- the concrete step-indexed invariant. -/
def InvS (xs ys : List (List Bool)) (cR : List Bool) (c0 D : Nat) (i : Nat) (s : List Bool) : Prop :=
  SShP s /\ Exists fun y : Ty.D (CT TP) =>
    s = st (cList (fun x => x) xs) cR (enc (cList (fun x => x) ys) []) (cV (vc (CT TP) y)) /\
    (cV (vc (CT TP) y)).length <= c0 + i * D

theorem ar_grow (a c i D : Nat) (h : a <= c + i * D) : a + D <= c + (i + 1) * D := by
  have e : c + (i + 1) * D = (c + i * D) + D := by lib_nat
  rw [e]
  exact Nat.add_le_add_right h D

theorem invS_step (xs ys : List (List Bool)) (cR : List Bool) (Y c0 : Nat)
    (hY : forall y', List.Mem y' ys -> y'.length <= Y) (i : Nat) (s : List Bool)
    (h : InvS xs ys cR c0 (12 * xs.length + 36 * Y + 12) i s) :
    InvS xs ys cR c0 (12 * xs.length + 36 * Y + 12) (i + 1) (stepR (Fr2 QF (ptL (P := .list .bool) (fun z => z))) s) :=
  match h with
  | ⟨hS, y, e, hl⟩ => by
    refine ⟨Found.Pnp3210.sshP_step s hS, outR2 QF (ptL (P := .list .bool) (fun z => z)) xs ys cR y, ?_, ?_⟩
    · rw [e]
      exact step_shape xs ys cR y
    · exact Nat.le_trans (Found.Pnp3226.out_grow QF xs ys cR Y hY y) (ar_grow _ c0 i _ hl)

theorem invS_len (xs ys : List (List Bool)) (cR : List Bool) (c0 D i J : Nat) (hi : i <= J) (s : List Bool)
    (h : InvS xs ys cR c0 D i s) :
    s.length <= (st (cList (fun x => x) xs) cR (enc (cList (fun x => x) ys) []) []).length + 4 * (c0 + J * D) :=
  match h with
  | ⟨_, y, e, hl⟩ => by
    rw [e, st_len]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.le_trans hl (Nat.add_le_add_left (Nat.mul_le_mul_right D hi) c0))) _

/-- **the loop as one program, with the invariant discharged.** -/
theorem cf_loopG7 (hpN : Found.Pnp3035.NPinP) (R : List Bool -> Prop) (Pt : List Bool -> List Bool)
    (Bh2 : PE) (hB2 : forall k, 18 <= pe Bh2 k) (cPt : CompF (fun _ => True) Pt)
    (hPt : forall s, SShP s -> forall y, Pt (enc (c0S s) y) = cV (vc TP ((ptL (P := .list .bool) (fun z => z)) (enc (c0S s) y))))
    (x0 jf : List Bool -> List Bool) (jl : List Bool -> Nat) (cx : CompF R x0) (cj : CompF R jf)
    (hjn : forall z, R z -> jf z = tr (jl z)) (B : PE)
    (hst : forall z, R z -> Exists fun M : Nat => Exists fun T : List Bool => Exists fun n : Nat => Exists fun L : Nat => Exists fun l : Nat =>
      Exists fun hh : Nat => Exists fun gs : List (List Bool) => Exists fun rest : List Bool =>
      Exists fun pts : List (List Bool) =>
        x0 z = (st (cList (fun x => x) (seedL tr M)) (enc T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest))))) (enc (cList (fun x => x) pts) []) (cV (vc (CT TP) (((0 : Nat), []) : Ty.D (CT TP))))) /\ M <= gs.length /\ 0 < gs.length /\
        (forall m, m < gs.length -> Exists fun ws : List (List Bool) => selS gs m = cList (fun x => x) ws) /\
        (forall y, List.Mem y pts -> pow2 y.length = T.length))
    (xsZ ysZ : List Bool -> List (List Bool)) (cRZ : List Bool -> List Bool) (YZ : List Bool -> Nat)
    (hx0 : forall z, R z -> x0 z = st (cList (fun x => x) (xsZ z)) (cRZ z) (enc (cList (fun x => x) (ysZ z)) [])
      (cV (vc (CT TP) (((0 : Nat), []) : Ty.D (CT TP)))))
    (hY : forall z, R z -> forall y', List.Mem y' (ysZ z) -> y'.length <= YZ z)
    (hB : forall z, R z -> (st (cList (fun x => x) (xsZ z)) (cRZ z) (enc (cList (fun x => x) (ysZ z)) []) []).length +
      4 * ((cV (vc (CT TP) (((0 : Nat), []) : Ty.D (CT TP)))).length + jl z * (12 * (xsZ z).length + 36 * YZ z + 12)) <= pe B z.length) :
    CompF R (fun z => iterL (stepR (Fr2 QF (ptL (P := .list .bool) (fun z => z)))) (jl z) (x0 z)) :=
  Found.Pnp3235.cf_loopG6T hpN R Pt Bh2 hB2 cPt hPt x0 jf jl cx cj hjn B
    (fun z => InvS (xsZ z) (ysZ z) (cRZ z) (cV (vc (CT TP) (((0 : Nat), []) : Ty.D (CT TP)))).length
      (12 * (xsZ z).length + 36 * YZ z + 12))
    (fun z hz => ⟨Found.Pnp3213.sshP_of (x0 z) (hst z hz), ((0 : Nat), []), hx0 z hz, Nat.le_add_right _ _⟩)
    (fun z hz i s _ h => invS_step (xsZ z) (ysZ z) (cRZ z) (YZ z) _ (hY z hz) i s h)
    hst
    (fun z hz i s hi h => ⟨h.1, Nat.le_trans (invS_len (xsZ z) (ysZ z) (cRZ z) _ _ i (jl z) (Nat.le_of_lt hi) s h) (hB z hz)⟩)

end Found.Pnp3236

#print axioms Found.Pnp3236.ar_st
#print axioms Found.Pnp3236.st_len
#print axioms Found.Pnp3236.step_shape
#print axioms Found.Pnp3236.ar_grow
#print axioms Found.Pnp3236.invS_step
#print axioms Found.Pnp3236.invS_len
#print axioms Found.Pnp3236.cf_loopG7
