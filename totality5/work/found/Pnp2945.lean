/-
  T330 piece 2945. found/Pnp2945 -- cell 3, step C3-7 (s2c-1): one fixed step of the restriction transducer on
  encoded states. The transducer of Pnp2943 is put in the form of the formula evaluator (Pnp2444): a state with
  control s, rest r and output o is the list mkT (tr (tg s)) (tr (jj s)) (tr (mm s)) (tr k) a r o of seven encoded
  fields (tag, counter j, counter m, threshold k, restriction bits a, rest, output). The step gT is written with
  selE, tk, dp, lead, enc and append only: the tag selects among seven cases (sw7), the next bit among two (bsw),
  the counter m among 0, 1 and larger (msw), and the constant code cc a j is selected by the bit nthB a j read as
  lead (tk 1 (dp j a)) (ld_nth, ccE_ok). Then gT on a state with a nonempty rest b :: r is the state of nx k s b with
  rest r and output o ++ em k a s b (gT_ok), and gT fixes a state with empty rest (gT_nil). The next piece makes gT
  CompF and iterates it.
    * mkT, p0..p6, pj7, sw7, sw0..sw6, ltn, bsw, bswF, bswT, msw, msw0, msw1, msw2, tk0', ld_nth, ccE, ccE_ok, tg, jj, mm,
      nTag, nJ, nM, nE, nTag_ok, nJ_ok, nM_ok, nE_ok, dp1c, gT, gT_ok, gT_nil.
  CIC dependence: none.
-/
import found.Pnp2943
import found.Pnp2444
namespace Found.Pnp2945
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf308 (lead)
open Found.Owf219 (fE sE fE_enc sE_enc)
open Found.Pnp241 (selE sel_le sel_gt)
open Found.Pnp2943 (St em nx cc)

def mkT (t j m k a r o : List Bool) : List Bool := enc t (enc j (enc m (enc k (enc a (enc r (enc o []))))))

def p0 (z : List Bool) : List Bool := fE z
def p1 (z : List Bool) : List Bool := fE (sE z)
def p2 (z : List Bool) : List Bool := fE (sE (sE z))
def p3 (z : List Bool) : List Bool := fE (sE (sE (sE z)))
def p4 (z : List Bool) : List Bool := fE (sE (sE (sE (sE z))))
def p5 (z : List Bool) : List Bool := fE (sE (sE (sE (sE (sE z)))))
def p6 (z : List Bool) : List Bool := fE (sE (sE (sE (sE (sE (sE z))))))

theorem pj7 (t j m k a r o : List Bool) : p0 (mkT t j m k a r o) = t /\ p1 (mkT t j m k a r o) = j /\
    p2 (mkT t j m k a r o) = m /\ p3 (mkT t j m k a r o) = k /\ p4 (mkT t j m k a r o) = a /\
    p5 (mkT t j m k a r o) = r /\ p6 (mkT t j m k a r o) = o := by
  refine ⟨fE_enc _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show fE (sE (enc t _)) = j
    rw [sE_enc, fE_enc]
  · show fE (sE (sE (enc t (enc j _)))) = m
    rw [sE_enc, sE_enc, fE_enc]
  · show fE (sE (sE (sE (enc t (enc j (enc m _)))))) = k
    rw [sE_enc, sE_enc, sE_enc, fE_enc]
  · show fE (sE (sE (sE (sE (enc t (enc j (enc m (enc k _)))))))) = a
    rw [sE_enc, sE_enc, sE_enc, sE_enc, fE_enc]
  · show fE (sE (sE (sE (sE (sE (enc t (enc j (enc m (enc k (enc a _)))))))))) = r
    rw [sE_enc, sE_enc, sE_enc, sE_enc, sE_enc, fE_enc]
  · show fE (sE (sE (sE (sE (sE (sE (enc t (enc j (enc m (enc k (enc a (enc r _)))))))))))) = o
    rw [sE_enc, sE_enc, sE_enc, sE_enc, sE_enc, sE_enc, fE_enc]

/-- the seven-way selection on the tag. -/
def sw7 (A0 A1 A2 A3 A4 A5 A6 : List Bool) (t : Nat) : List Bool :=
  selE A0 (selE A1 (selE A2 (selE A3 (selE A4 (selE A5 A6 t 5) t 4) t 3) t 2) t 1) t 0

theorem ltn (j d : Nat) : j < j + d + 1 := Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (Nat.succ_le_succ (Nat.le_add_right j d))

theorem sw0 (A0 A1 A2 A3 A4 A5 A6 : List Bool) : sw7 A0 A1 A2 A3 A4 A5 A6 0 = A0 := by
  unfold sw7
  rw [sel_le _ _ 0 0 (Nat.le_refl 0)]

theorem sw1 (A0 A1 A2 A3 A4 A5 A6 : List Bool) : sw7 A0 A1 A2 A3 A4 A5 A6 1 = A1 := by
  unfold sw7
  rw [sel_gt _ _ 1 0 (ltn 0 0), sel_le _ _ 1 1 (Nat.le_refl 1)]

theorem sw2 (A0 A1 A2 A3 A4 A5 A6 : List Bool) : sw7 A0 A1 A2 A3 A4 A5 A6 2 = A2 := by
  unfold sw7
  rw [sel_gt _ _ 2 0 (ltn 0 1), sel_gt _ _ 2 1 (ltn 1 0), sel_le _ _ 2 2 (Nat.le_refl 2)]

theorem sw3 (A0 A1 A2 A3 A4 A5 A6 : List Bool) : sw7 A0 A1 A2 A3 A4 A5 A6 3 = A3 := by
  unfold sw7
  rw [sel_gt _ _ 3 0 (ltn 0 2), sel_gt _ _ 3 1 (ltn 1 1), sel_gt _ _ 3 2 (ltn 2 0), sel_le _ _ 3 3 (Nat.le_refl 3)]

theorem sw4 (A0 A1 A2 A3 A4 A5 A6 : List Bool) : sw7 A0 A1 A2 A3 A4 A5 A6 4 = A4 := by
  unfold sw7
  rw [sel_gt _ _ 4 0 (ltn 0 3), sel_gt _ _ 4 1 (ltn 1 2), sel_gt _ _ 4 2 (ltn 2 1), sel_gt _ _ 4 3 (ltn 3 0), sel_le _ _ 4 4 (Nat.le_refl 4)]

theorem sw5 (A0 A1 A2 A3 A4 A5 A6 : List Bool) : sw7 A0 A1 A2 A3 A4 A5 A6 5 = A5 := by
  unfold sw7
  rw [sel_gt _ _ 5 0 (ltn 0 4), sel_gt _ _ 5 1 (ltn 1 3), sel_gt _ _ 5 2 (ltn 2 2), sel_gt _ _ 5 3 (ltn 3 1), sel_gt _ _ 5 4 (ltn 4 0), sel_le _ _ 5 5 (Nat.le_refl 5)]

theorem sw6 (A0 A1 A2 A3 A4 A5 A6 : List Bool) : sw7 A0 A1 A2 A3 A4 A5 A6 6 = A6 := by
  unfold sw7
  rw [sel_gt _ _ 6 0 (ltn 0 5), sel_gt _ _ 6 1 (ltn 1 4), sel_gt _ _ 6 2 (ltn 2 3), sel_gt _ _ 6 3 (ltn 3 2), sel_gt _ _ 6 4 (ltn 4 1), sel_gt _ _ 6 5 (ltn 5 0)]

theorem tk0' : forall l : List Bool, tk 0 l = []
  | [] => rfl
  | _ :: _ => rfl

/-- the selection on the next bit. -/
def bsw (F T r : List Bool) : List Bool := selE F T (lead (tk 1 r)) 0

theorem bswF (F T r : List Bool) : bsw F T (false :: r) = F := sel_le _ _ 0 0 (Nat.le_refl 0)

theorem bswT (F T r : List Bool) : bsw F T (true :: r) = T := by
  show selE F T (lead (true :: tk 0 r)) 0 = T
  rw [tk0' r]
  exact sel_gt _ _ _ 0 (Nat.lt_succ_self 0)

/-- the selection on the counter m: 0, 1 or larger. -/
def msw (A0 A1 A2 : List Bool) (m : Nat) : List Bool := selE A0 (selE A1 A2 m 1) m 0

theorem msw0 (A0 A1 A2 : List Bool) : msw A0 A1 A2 0 = A0 := sel_le _ _ 0 0 (Nat.le_refl 0)

theorem msw1 (A0 A1 A2 : List Bool) : msw A0 A1 A2 1 = A1 := by
  unfold msw
  rw [sel_gt _ _ 1 0 (ltn 0 0), sel_le _ _ 1 1 (Nat.le_refl 1)]

theorem msw2 (A0 A1 A2 : List Bool) (m : Nat) : msw A0 A1 A2 (m + 2) = A2 := by
  unfold msw
  rw [sel_gt _ _ (m + 2) 0 (Nat.zero_lt_succ (m + 1)), sel_gt _ _ (m + 2) 1 (Nat.succ_lt_succ (Nat.zero_lt_succ m))]

theorem ld_nth : forall (a : List Bool) (j : Nat),
    lead (tk 1 (dp j a)) = (match LibAccLayerC.nthB a j with | true => 1 | false => 0)
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | false :: _, 0 => rfl
  | true :: l, 0 => by
    show lead (true :: tk 0 l) = 1
    rw [tk0' l]
    rfl
  | _ :: l, j + 1 => ld_nth l j

/-- the constant code, selected by a bit of a. -/
def ccE (a : List Bool) (j : Nat) : List Bool := selE [true, false, true, false] [true, false, false, false] (lead (tk 1 (dp j a))) 0

theorem ccE_ok (a : List Bool) (j : Nat) : ccE a j = cc a j := by
  unfold ccE
  rw [ld_nth a j]
  unfold cc
  cases LibAccLayerC.nthB a j with
  | false => exact sel_le _ _ 0 0 (Nat.le_refl 0)
  | true => exact sel_gt _ _ 1 0 (Nat.lt_succ_self 0)

def tg : St -> Nat
  | .af => 0
  | .af0 => 1
  | .af1 => 2
  | .af10 => 3
  | .afl => 4
  | .md => 5
  | .vr _ _ => 6

def jj : St -> Nat
  | .vr j _ => j
  | .af => 0
  | .af0 => 0
  | .af1 => 0
  | .af10 => 0
  | .afl => 0
  | .md => 0

def mm : St -> Nat
  | .vr _ m => m
  | .af => 0
  | .af0 => 0
  | .af1 => 0
  | .af10 => 0
  | .afl => 0
  | .md => 0

def nTag (t : Nat) (r : List Bool) : List Bool :=
  sw7 (bsw (tr 1) (tr 2) r) (bsw (tr 6) (tr 0) r) (bsw (tr 3) (tr 5) r) (tr 4) (bsw (tr 4) (tr 0) r) (bsw (tr 4) (tr 5) r)
    (bsw (tr 4) (tr 6) r) t

def nJ (t : Nat) (j r : List Bool) : List Bool := sw7 [] [] [] [] [] [] (bsw [] (true :: j) r) t

def nM (t : Nat) (m kk r : List Bool) : List Bool := sw7 [] (bsw kk [] r) [] [] [] [] (bsw [] (dp 1 m) r) t

def nE (t j m k : Nat) (a r : List Bool) : List Bool :=
  sw7 [] (bsw (selE [false, false] [] k 0) [false, true] r) (bsw [] [true, true] r) (bsw [true, false, false] [true, false, true] r)
    (bsw [false] [true] r) (bsw [false] [true] r)
    (bsw (msw [false] (ccE a j) (ccE a j) m) (msw [true] [false, false] [] m) r) t

theorem nTag_ok (k : Nat) (r : List Bool) : forall (s : St) (b : Bool), nTag (tg s) (b :: r) = tr (tg (nx k s b))
  | .af, false => by
    show sw7 _ _ _ _ _ _ _ 0 = _
    rw [sw0, bswF] <;> rfl
  | .af, true => by
    show sw7 _ _ _ _ _ _ _ 0 = _
    rw [sw0, bswT] <;> rfl
  | .af0, false => by
    show sw7 _ _ _ _ _ _ _ 1 = _
    rw [sw1, bswF] <;> rfl
  | .af0, true => by
    show sw7 _ _ _ _ _ _ _ 1 = _
    rw [sw1, bswT] <;> rfl
  | .af1, false => by
    show sw7 _ _ _ _ _ _ _ 2 = _
    rw [sw2, bswF] <;> rfl
  | .af1, true => by
    show sw7 _ _ _ _ _ _ _ 2 = _
    rw [sw2, bswT] <;> rfl
  | .af10, false => by
    show sw7 _ _ _ _ _ _ _ 3 = _
    rw [sw3] <;> rfl
  | .af10, true => by
    show sw7 _ _ _ _ _ _ _ 3 = _
    rw [sw3] <;> rfl
  | .afl, false => by
    show sw7 _ _ _ _ _ _ _ 4 = _
    rw [sw4, bswF] <;> rfl
  | .afl, true => by
    show sw7 _ _ _ _ _ _ _ 4 = _
    rw [sw4, bswT] <;> rfl
  | .md, false => by
    show sw7 _ _ _ _ _ _ _ 5 = _
    rw [sw5, bswF] <;> rfl
  | .md, true => by
    show sw7 _ _ _ _ _ _ _ 5 = _
    rw [sw5, bswT] <;> rfl
  | .vr _ 0, false => by
    show sw7 _ _ _ _ _ _ _ 6 = _
    rw [sw6, bswF] <;> rfl
  | .vr _ 0, true => by
    show sw7 _ _ _ _ _ _ _ 6 = _
    rw [sw6, bswT] <;> rfl
  | .vr _ 1, false => by
    show sw7 _ _ _ _ _ _ _ 6 = _
    rw [sw6, bswF] <;> rfl
  | .vr _ 1, true => by
    show sw7 _ _ _ _ _ _ _ 6 = _
    rw [sw6, bswT] <;> rfl
  | .vr _ (_ + 2), false => by
    show sw7 _ _ _ _ _ _ _ 6 = _
    rw [sw6, bswF] <;> rfl
  | .vr _ (_ + 2), true => by
    show sw7 _ _ _ _ _ _ _ 6 = _
    rw [sw6, bswT] <;> rfl

theorem nJ_ok (k : Nat) (r : List Bool) : forall (s : St) (b : Bool), nJ (tg s) (tr (jj s)) (b :: r) = tr (jj (nx k s b))
  | .af, false => by
    show sw7 _ _ _ _ _ _ _ 0 = _
    rw [sw0] <;> rfl
  | .af, true => by
    show sw7 _ _ _ _ _ _ _ 0 = _
    rw [sw0] <;> rfl
  | .af0, false => by
    show sw7 _ _ _ _ _ _ _ 1 = _
    rw [sw1] <;> rfl
  | .af0, true => by
    show sw7 _ _ _ _ _ _ _ 1 = _
    rw [sw1] <;> rfl
  | .af1, false => by
    show sw7 _ _ _ _ _ _ _ 2 = _
    rw [sw2] <;> rfl
  | .af1, true => by
    show sw7 _ _ _ _ _ _ _ 2 = _
    rw [sw2] <;> rfl
  | .af10, false => by
    show sw7 _ _ _ _ _ _ _ 3 = _
    rw [sw3] <;> rfl
  | .af10, true => by
    show sw7 _ _ _ _ _ _ _ 3 = _
    rw [sw3] <;> rfl
  | .afl, false => by
    show sw7 _ _ _ _ _ _ _ 4 = _
    rw [sw4] <;> rfl
  | .afl, true => by
    show sw7 _ _ _ _ _ _ _ 4 = _
    rw [sw4] <;> rfl
  | .md, false => by
    show sw7 _ _ _ _ _ _ _ 5 = _
    rw [sw5] <;> rfl
  | .md, true => by
    show sw7 _ _ _ _ _ _ _ 5 = _
    rw [sw5] <;> rfl
  | .vr _ 0, false => by
    show sw7 _ _ _ _ _ _ _ 6 = _
    rw [sw6, bswF] <;> rfl
  | .vr _ 0, true => by
    show sw7 _ _ _ _ _ _ _ 6 = _
    rw [sw6, bswT] <;> rfl
  | .vr _ 1, false => by
    show sw7 _ _ _ _ _ _ _ 6 = _
    rw [sw6, bswF] <;> rfl
  | .vr _ 1, true => by
    show sw7 _ _ _ _ _ _ _ 6 = _
    rw [sw6, bswT] <;> rfl
  | .vr _ (_ + 2), false => by
    show sw7 _ _ _ _ _ _ _ 6 = _
    rw [sw6, bswF] <;> rfl
  | .vr _ (_ + 2), true => by
    show sw7 _ _ _ _ _ _ _ 6 = _
    rw [sw6, bswT] <;> rfl

theorem nM_ok (k : Nat) (r : List Bool) : forall (s : St) (b : Bool), nM (tg s) (tr (mm s)) (tr k) (b :: r) = tr (mm (nx k s b))
  | .af, false => by
    show sw7 _ _ _ _ _ _ _ 0 = _
    rw [sw0] <;> rfl
  | .af, true => by
    show sw7 _ _ _ _ _ _ _ 0 = _
    rw [sw0] <;> rfl
  | .af0, false => by
    show sw7 _ _ _ _ _ _ _ 1 = _
    rw [sw1, bswF] <;> rfl
  | .af0, true => by
    show sw7 _ _ _ _ _ _ _ 1 = _
    rw [sw1, bswT] <;> rfl
  | .af1, false => by
    show sw7 _ _ _ _ _ _ _ 2 = _
    rw [sw2] <;> rfl
  | .af1, true => by
    show sw7 _ _ _ _ _ _ _ 2 = _
    rw [sw2] <;> rfl
  | .af10, false => by
    show sw7 _ _ _ _ _ _ _ 3 = _
    rw [sw3] <;> rfl
  | .af10, true => by
    show sw7 _ _ _ _ _ _ _ 3 = _
    rw [sw3] <;> rfl
  | .afl, false => by
    show sw7 _ _ _ _ _ _ _ 4 = _
    rw [sw4] <;> rfl
  | .afl, true => by
    show sw7 _ _ _ _ _ _ _ 4 = _
    rw [sw4] <;> rfl
  | .md, false => by
    show sw7 _ _ _ _ _ _ _ 5 = _
    rw [sw5] <;> rfl
  | .md, true => by
    show sw7 _ _ _ _ _ _ _ 5 = _
    rw [sw5] <;> rfl
  | .vr _ 0, false => by
    show sw7 _ _ _ _ _ _ _ 6 = _
    rw [sw6, bswF] <;> rfl
  | .vr _ 0, true => by
    show sw7 _ _ _ _ _ _ _ 6 = _
    rw [sw6, bswT] <;> rfl
  | .vr _ 1, false => by
    show sw7 _ _ _ _ _ _ _ 6 = _
    rw [sw6, bswF] <;> rfl
  | .vr _ 1, true => by
    show sw7 _ _ _ _ _ _ _ 6 = _
    rw [sw6, bswT] <;> rfl
  | .vr _ (_ + 2), false => by
    show sw7 _ _ _ _ _ _ _ 6 = _
    rw [sw6, bswF] <;> rfl
  | .vr _ (_ + 2), true => by
    show sw7 _ _ _ _ _ _ _ 6 = _
    rw [sw6, bswT] <;> rfl

theorem nE_ok (k : Nat) (a r : List Bool) : forall (s : St) (b : Bool), nE (tg s) (jj s) (mm s) k a (b :: r) = em k a s b
  | .af, false => by
    show sw7 _ _ _ _ _ _ _ 0 = _
    rw [sw0] <;> rfl
  | .af, true => by
    show sw7 _ _ _ _ _ _ _ 0 = _
    rw [sw0] <;> rfl
  | .af0, false => by
    show sw7 _ _ _ _ _ _ _ 1 = _
    rw [sw1, bswF]
    cases k with
    | zero => exact sel_le _ _ 0 0 (Nat.le_refl 0)
    | succ k => exact sel_gt _ _ _ 0 (Nat.zero_lt_succ k)
  | .af0, true => by
    show sw7 _ _ _ _ _ _ _ 1 = _
    rw [sw1, bswT] <;> rfl
  | .af1, false => by
    show sw7 _ _ _ _ _ _ _ 2 = _
    rw [sw2, bswF] <;> rfl
  | .af1, true => by
    show sw7 _ _ _ _ _ _ _ 2 = _
    rw [sw2, bswT] <;> rfl
  | .af10, false => by
    show sw7 _ _ _ _ _ _ _ 3 = _
    rw [sw3, bswF] <;> rfl
  | .af10, true => by
    show sw7 _ _ _ _ _ _ _ 3 = _
    rw [sw3, bswT] <;> rfl
  | .afl, false => by
    show sw7 _ _ _ _ _ _ _ 4 = _
    rw [sw4, bswF] <;> rfl
  | .afl, true => by
    show sw7 _ _ _ _ _ _ _ 4 = _
    rw [sw4, bswT] <;> rfl
  | .md, false => by
    show sw7 _ _ _ _ _ _ _ 5 = _
    rw [sw5, bswF] <;> rfl
  | .md, true => by
    show sw7 _ _ _ _ _ _ _ 5 = _
    rw [sw5, bswT] <;> rfl
  | .vr _ 0, false => by
    show sw7 _ _ _ _ _ _ _ 6 = _
    rw [sw6, bswF]
    show msw _ _ _ 0 = _
    rw [msw0] <;> rfl
  | .vr _ 0, true => by
    show sw7 _ _ _ _ _ _ _ 6 = _
    rw [sw6, bswT]
    show msw _ _ _ 0 = _
    rw [msw0] <;> rfl
  | .vr _ 1, false => by
    show sw7 _ _ _ _ _ _ _ 6 = _
    rw [sw6, bswF]
    show msw _ _ _ 1 = _
    rw [msw1, ccE_ok] <;> rfl
  | .vr _ 1, true => by
    show sw7 _ _ _ _ _ _ _ 6 = _
    rw [sw6, bswT]
    show msw _ _ _ 1 = _
    rw [msw1] <;> rfl
  | .vr _ (_ + 2), false => by
    show sw7 _ _ _ _ _ _ _ 6 = _
    rw [sw6, bswF]
    show msw _ _ _ (_ + 2) = _
    rw [msw2, ccE_ok] <;> rfl
  | .vr _ (_ + 2), true => by
    show sw7 _ _ _ _ _ _ _ 6 = _
    rw [sw6, bswT]
    show msw _ _ _ (_ + 2) = _
    rw [msw2] <;> rfl

theorem dp1c (b : Bool) (r : List Bool) : dp 1 (b :: r) = r := Found.Pnp2437.dp0 r

/-- the step on encoded states. -/
def gT (z : List Bool) : List Bool :=
  selE z (mkT (nTag (p0 z).length (p5 z)) (nJ (p0 z).length (p1 z) (p5 z)) (nM (p0 z).length (p2 z) (p3 z) (p5 z))
    (p3 z) (p4 z) (dp 1 (p5 z)) (p6 z ++ nE (p0 z).length (p1 z).length (p2 z).length (p3 z).length (p4 z) (p5 z)))
    (p5 z).length 0

/-- **One step on a state with a nonempty rest.** -/
theorem gT_ok (k : Nat) (a : List Bool) (s : St) (b : Bool) (r o : List Bool) :
    gT (mkT (tr (tg s)) (tr (jj s)) (tr (mm s)) (tr k) a (b :: r) o) =
      mkT (tr (tg (nx k s b))) (tr (jj (nx k s b))) (tr (mm (nx k s b))) (tr k) a r (o ++ em k a s b) := by
  have h := pj7 (tr (tg s)) (tr (jj s)) (tr (mm s)) (tr k) a (b :: r) o
  unfold gT
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2]
  rw [sel_gt _ _ (b :: r).length 0 (Nat.zero_lt_succ r.length)]
  rw [Found.Owf147.tr_len (tg s), Found.Owf147.tr_len (jj s), Found.Owf147.tr_len (mm s), Found.Owf147.tr_len k]
  rw [nTag_ok k r s b, nJ_ok k r s b, nM_ok k r s b, nE_ok k a r s b, dp1c b r]

/-- a state with an empty rest is fixed. -/
theorem gT_nil (t j m kk a o : List Bool) : gT (mkT t j m kk a [] o) = mkT t j m kk a [] o := by
  unfold gT
  rw [(pj7 t j m kk a [] o).2.2.2.2.2.1]
  exact sel_le _ _ 0 0 (Nat.le_refl 0)

end Found.Pnp2945

#print axioms Found.Pnp2945.pj7
#print axioms Found.Pnp2945.ltn
#print axioms Found.Pnp2945.sw0
#print axioms Found.Pnp2945.sw1
#print axioms Found.Pnp2945.sw2
#print axioms Found.Pnp2945.sw3
#print axioms Found.Pnp2945.sw4
#print axioms Found.Pnp2945.sw5
#print axioms Found.Pnp2945.sw6
#print axioms Found.Pnp2945.tk0'
#print axioms Found.Pnp2945.bswF
#print axioms Found.Pnp2945.bswT
#print axioms Found.Pnp2945.msw0
#print axioms Found.Pnp2945.msw1
#print axioms Found.Pnp2945.msw2
#print axioms Found.Pnp2945.ld_nth
#print axioms Found.Pnp2945.ccE_ok
#print axioms Found.Pnp2945.nTag_ok
#print axioms Found.Pnp2945.nJ_ok
#print axioms Found.Pnp2945.nM_ok
#print axioms Found.Pnp2945.nE_ok
#print axioms Found.Pnp2945.dp1c
#print axioms Found.Pnp2945.gT_ok
#print axioms Found.Pnp2945.gT_nil
