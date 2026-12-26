/-
  T330 piece 2956. found/Pnp2956 -- cell 3, step C3-7 (s2e-2): one fixed step of the capped restriction transducer
  (Pnp2955) on encoded states, in the form of Pnp2945. A state with control s, rest r and output o is the list
  mk8 (tr (tg3 s)) (tr (jj3 s)) (tr (mm3 s)) (tr n) (tr k) a r o of eight encoded fields (tag 0..8, counter j, counter m
  or the cap counter c of vc, cap n, threshold k, restriction bits a, rest, output). The step gT3 uses selE, tk, dp,
  lead, enc and append only: a nine-way selection on the tag (sw9), the next bit (bsw), the counter (msw, mswS) and the
  threshold k (selE on k). Then gT3 on a state with a nonempty rest b :: r is the state of nx3 n k s b with rest r and
  output o ++ em3 k a s b (gT3_ok), and gT3 fixes a state with empty rest (gT3_nil).
    * mk8, q0..q7, pj8, sw9, s9_0..s9_8, mswS, tg3, jj3, mm3, nTag3, nJ3, nM3, nE3, nTag3_ok, nJ3_ok, nM3_ok, nE3_ok,
      gT3, gT3_ok, gT3_nil.
  CIC dependence: none.
-/
import found.Pnp2955
import found.Pnp2945
namespace Found.Pnp2956
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf219 (fE sE fE_enc sE_enc)
open Found.Pnp241 (selE sel_le sel_gt)
open Found.Pnp2945 (ltn bsw bswF bswT msw msw0 msw1 msw2 ccE ccE_ok dp1c)
open Found.Pnp2955 (St3 em3 nx3)

def mk8 (t j m nn kk a r o : List Bool) : List Bool := enc t (enc j (enc m (enc nn (enc kk (enc a (enc r (enc o [])))))))

def q0 (z : List Bool) : List Bool := fE (z)
def q1 (z : List Bool) : List Bool := fE (sE (z))
def q2 (z : List Bool) : List Bool := fE (sE (sE (z)))
def q3 (z : List Bool) : List Bool := fE (sE (sE (sE (z))))
def q4 (z : List Bool) : List Bool := fE (sE (sE (sE (sE (z)))))
def q5 (z : List Bool) : List Bool := fE (sE (sE (sE (sE (sE (z))))))
def q6 (z : List Bool) : List Bool := fE (sE (sE (sE (sE (sE (sE (z)))))))
def q7 (z : List Bool) : List Bool := fE (sE (sE (sE (sE (sE (sE (sE (z))))))))

theorem pj8 (t j m nn kk a r o : List Bool) : q0 (mk8 t j m nn kk a r o) = t /\ q1 (mk8 t j m nn kk a r o) = j /\ q2 (mk8 t j m nn kk a r o) = m /\ q3 (mk8 t j m nn kk a r o) = nn /\ q4 (mk8 t j m nn kk a r o) = kk /\ q5 (mk8 t j m nn kk a r o) = a /\ q6 (mk8 t j m nn kk a r o) = r /\ q7 (mk8 t j m nn kk a r o) = o := by
  refine ⟨fE_enc _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show fE (sE ((enc t (enc j _)))) = j
    rw [sE_enc, fE_enc]
  · show fE (sE (sE ((enc t (enc j (enc m _)))))) = m
    rw [sE_enc, sE_enc, fE_enc]
  · show fE (sE (sE (sE ((enc t (enc j (enc m (enc nn _)))))))) = nn
    rw [sE_enc, sE_enc, sE_enc, fE_enc]
  · show fE (sE (sE (sE (sE ((enc t (enc j (enc m (enc nn (enc kk _)))))))))) = kk
    rw [sE_enc, sE_enc, sE_enc, sE_enc, fE_enc]
  · show fE (sE (sE (sE (sE (sE ((enc t (enc j (enc m (enc nn (enc kk (enc a _)))))))))))) = a
    rw [sE_enc, sE_enc, sE_enc, sE_enc, sE_enc, fE_enc]
  · show fE (sE (sE (sE (sE (sE (sE ((enc t (enc j (enc m (enc nn (enc kk (enc a (enc r _)))))))))))))) = r
    rw [sE_enc, sE_enc, sE_enc, sE_enc, sE_enc, sE_enc, fE_enc]
  · show fE (sE (sE (sE (sE (sE (sE (sE ((enc t (enc j (enc m (enc nn (enc kk (enc a (enc r (enc o _)))))))))))))))) = o
    rw [sE_enc, sE_enc, sE_enc, sE_enc, sE_enc, sE_enc, sE_enc, fE_enc]

/-- the nine-way selection on the tag. -/
def sw9 (A0 A1 A2 A3 A4 A5 A6 A7 A8 : List Bool) (t : Nat) : List Bool :=
  selE A0 (selE A1 (selE A2 (selE A3 (selE A4 (selE A5 (selE A6 (selE A7 A8 t 7) t 6) t 5) t 4) t 3) t 2) t 1) t 0

theorem s9_0 (A0 A1 A2 A3 A4 A5 A6 A7 A8 : List Bool) : sw9 A0 A1 A2 A3 A4 A5 A6 A7 A8 0 = A0 := by
  unfold sw9
  rw [sel_le _ _ 0 0 (Nat.le_refl 0)]

theorem s9_1 (A0 A1 A2 A3 A4 A5 A6 A7 A8 : List Bool) : sw9 A0 A1 A2 A3 A4 A5 A6 A7 A8 1 = A1 := by
  unfold sw9
  rw [sel_gt _ _ 1 0 (ltn 0 0), sel_le _ _ 1 1 (Nat.le_refl 1)]

theorem s9_2 (A0 A1 A2 A3 A4 A5 A6 A7 A8 : List Bool) : sw9 A0 A1 A2 A3 A4 A5 A6 A7 A8 2 = A2 := by
  unfold sw9
  rw [sel_gt _ _ 2 0 (ltn 0 1), sel_gt _ _ 2 1 (ltn 1 0), sel_le _ _ 2 2 (Nat.le_refl 2)]

theorem s9_3 (A0 A1 A2 A3 A4 A5 A6 A7 A8 : List Bool) : sw9 A0 A1 A2 A3 A4 A5 A6 A7 A8 3 = A3 := by
  unfold sw9
  rw [sel_gt _ _ 3 0 (ltn 0 2), sel_gt _ _ 3 1 (ltn 1 1), sel_gt _ _ 3 2 (ltn 2 0), sel_le _ _ 3 3 (Nat.le_refl 3)]

theorem s9_4 (A0 A1 A2 A3 A4 A5 A6 A7 A8 : List Bool) : sw9 A0 A1 A2 A3 A4 A5 A6 A7 A8 4 = A4 := by
  unfold sw9
  rw [sel_gt _ _ 4 0 (ltn 0 3), sel_gt _ _ 4 1 (ltn 1 2), sel_gt _ _ 4 2 (ltn 2 1), sel_gt _ _ 4 3 (ltn 3 0), sel_le _ _ 4 4 (Nat.le_refl 4)]

theorem s9_5 (A0 A1 A2 A3 A4 A5 A6 A7 A8 : List Bool) : sw9 A0 A1 A2 A3 A4 A5 A6 A7 A8 5 = A5 := by
  unfold sw9
  rw [sel_gt _ _ 5 0 (ltn 0 4), sel_gt _ _ 5 1 (ltn 1 3), sel_gt _ _ 5 2 (ltn 2 2), sel_gt _ _ 5 3 (ltn 3 1), sel_gt _ _ 5 4 (ltn 4 0), sel_le _ _ 5 5 (Nat.le_refl 5)]

theorem s9_6 (A0 A1 A2 A3 A4 A5 A6 A7 A8 : List Bool) : sw9 A0 A1 A2 A3 A4 A5 A6 A7 A8 6 = A6 := by
  unfold sw9
  rw [sel_gt _ _ 6 0 (ltn 0 5), sel_gt _ _ 6 1 (ltn 1 4), sel_gt _ _ 6 2 (ltn 2 3), sel_gt _ _ 6 3 (ltn 3 2), sel_gt _ _ 6 4 (ltn 4 1), sel_gt _ _ 6 5 (ltn 5 0), sel_le _ _ 6 6 (Nat.le_refl 6)]

theorem s9_7 (A0 A1 A2 A3 A4 A5 A6 A7 A8 : List Bool) : sw9 A0 A1 A2 A3 A4 A5 A6 A7 A8 7 = A7 := by
  unfold sw9
  rw [sel_gt _ _ 7 0 (ltn 0 6), sel_gt _ _ 7 1 (ltn 1 5), sel_gt _ _ 7 2 (ltn 2 4), sel_gt _ _ 7 3 (ltn 3 3), sel_gt _ _ 7 4 (ltn 4 2), sel_gt _ _ 7 5 (ltn 5 1), sel_gt _ _ 7 6 (ltn 6 0), sel_le _ _ 7 7 (Nat.le_refl 7)]

theorem s9_8 (A0 A1 A2 A3 A4 A5 A6 A7 A8 : List Bool) : sw9 A0 A1 A2 A3 A4 A5 A6 A7 A8 8 = A8 := by
  unfold sw9
  rw [sel_gt _ _ 8 0 (ltn 0 7), sel_gt _ _ 8 1 (ltn 1 6), sel_gt _ _ 8 2 (ltn 2 5), sel_gt _ _ 8 3 (ltn 3 4), sel_gt _ _ 8 4 (ltn 4 3), sel_gt _ _ 8 5 (ltn 5 2), sel_gt _ _ 8 6 (ltn 6 1), sel_gt _ _ 8 7 (ltn 7 0)]

theorem mswS (A0 A1 : List Bool) : forall c : Nat, msw A0 A1 A1 (c + 1) = A1
  | 0 => msw1 A0 A1 A1
  | c + 1 => msw2 A0 A1 A1 c

def tg3 : St3 -> Nat
  | .af => 0
  | .af0 => 1
  | .af1 => 2
  | .af10 => 3
  | .af11 => 4
  | .mdc => 5
  | .afl => 6
  | .vr _ _ => 7
  | .vc _ => 8

def jj3 : St3 -> Nat
  | .vr j _ => j
  | .vc _ => 0
  | .af => 0
  | .af0 => 0
  | .af1 => 0
  | .af10 => 0
  | .af11 => 0
  | .mdc => 0
  | .afl => 0

def mm3 : St3 -> Nat
  | .vr _ m => m
  | .vc c => c
  | .af => 0
  | .af0 => 0
  | .af1 => 0
  | .af10 => 0
  | .af11 => 0
  | .mdc => 0
  | .afl => 0

def nTag3 (t k m : Nat) (r : List Bool) : List Bool :=
  sw9 (bsw (tr 1) (tr 2) r) (bsw (selE (tr 8) (tr 7) k 0) (tr 0) r) (bsw (tr 3) (tr 4) r) (tr 6) (bsw (tr 6) (tr 5) r)
    (bsw (tr 6) (tr 5) r) (bsw (tr 6) (tr 0) r) (bsw (tr 6) (msw (tr 8) (tr 8) (tr 7) m) r) (bsw (tr 6) (tr 8) r) t

def nJ3 (t m : Nat) (j r : List Bool) : List Bool := sw9 [] [] [] [] [] [] [] (bsw [] (msw [] [] (true :: j) m) r) [] t

def nM3 (t k m : Nat) (mm nn kk r : List Bool) : List Bool :=
  sw9 [] (bsw (selE nn kk k 0) [] r) [] [] [] [] [] (bsw [] (msw nn nn (dp 1 mm) m) r) (bsw [] (dp 1 mm) r) t

def nE3 (t j m k : Nat) (a r : List Bool) : List Bool :=
  sw9 [] (bsw (selE [false, false] [] k 0) [false, true] r) [] (bsw [true, false, false] [true, false, true] r)
    (bsw [true, false, true] [true, true, true] r) (bsw [false] [true] r) (bsw [false] [true] r)
    (bsw (msw [] (ccE a j) (ccE a j) m) (msw [] [false, false] [] m) r) (bsw [false] (msw [] [true] [true] m) r) t

theorem nTag3_ok (n k : Nat) (r : List Bool) : forall (s : St3) (b : Bool), nTag3 (tg3 s) k (mm3 s) (b :: r) = tr (tg3 (nx3 n k s b))
  | .af, false => by
    show sw9 _ _ _ _ _ _ _ _ _ 0 = _
    rw [s9_0]
    rw [bswF] <;> rfl
  | .af, true => by
    show sw9 _ _ _ _ _ _ _ _ _ 0 = _
    rw [s9_0]
    rw [bswT] <;> rfl
  | .af0, false => by
    show sw9 _ _ _ _ _ _ _ _ _ 1 = _
    rw [s9_1]
    rw [bswF]
    cases k with
    | zero => exact sel_le _ _ 0 0 (Nat.le_refl 0)
    | succ k => exact sel_gt _ _ _ 0 (Nat.zero_lt_succ k)
  | .af0, true => by
    show sw9 _ _ _ _ _ _ _ _ _ 1 = _
    rw [s9_1]
    rw [bswT] <;> rfl
  | .af1, false => by
    show sw9 _ _ _ _ _ _ _ _ _ 2 = _
    rw [s9_2]
    rw [bswF] <;> rfl
  | .af1, true => by
    show sw9 _ _ _ _ _ _ _ _ _ 2 = _
    rw [s9_2]
    rw [bswT] <;> rfl
  | .af10, false => by
    show sw9 _ _ _ _ _ _ _ _ _ 3 = _
    rw [s9_3] <;> rfl
  | .af10, true => by
    show sw9 _ _ _ _ _ _ _ _ _ 3 = _
    rw [s9_3] <;> rfl
  | .af11, false => by
    show sw9 _ _ _ _ _ _ _ _ _ 4 = _
    rw [s9_4]
    rw [bswF] <;> rfl
  | .af11, true => by
    show sw9 _ _ _ _ _ _ _ _ _ 4 = _
    rw [s9_4]
    rw [bswT] <;> rfl
  | .mdc, false => by
    show sw9 _ _ _ _ _ _ _ _ _ 5 = _
    rw [s9_5]
    rw [bswF] <;> rfl
  | .mdc, true => by
    show sw9 _ _ _ _ _ _ _ _ _ 5 = _
    rw [s9_5]
    rw [bswT] <;> rfl
  | .afl, false => by
    show sw9 _ _ _ _ _ _ _ _ _ 6 = _
    rw [s9_6]
    rw [bswF] <;> rfl
  | .afl, true => by
    show sw9 _ _ _ _ _ _ _ _ _ 6 = _
    rw [s9_6]
    rw [bswT] <;> rfl
  | .vr _ 0, false => by
    show sw9 _ _ _ _ _ _ _ _ _ 7 = _
    rw [s9_7]
    rw [bswF] <;> rfl
  | .vr _ 0, true => by
    show sw9 _ _ _ _ _ _ _ _ _ 7 = _
    rw [s9_7]
    rw [bswT]
    show msw _ _ _ 0 = _
    rw [msw0] <;> rfl
  | .vr _ 1, false => by
    show sw9 _ _ _ _ _ _ _ _ _ 7 = _
    rw [s9_7]
    rw [bswF] <;> rfl
  | .vr _ 1, true => by
    show sw9 _ _ _ _ _ _ _ _ _ 7 = _
    rw [s9_7]
    rw [bswT]
    show msw _ _ _ 1 = _
    rw [msw1] <;> rfl
  | .vr _ (m + 2), false => by
    show sw9 _ _ _ _ _ _ _ _ _ 7 = _
    rw [s9_7]
    rw [bswF] <;> rfl
  | .vr _ (m + 2), true => by
    show sw9 _ _ _ _ _ _ _ _ _ 7 = _
    rw [s9_7]
    rw [bswT]
    show msw _ _ _ (m + 2) = _
    rw [msw2] <;> rfl
  | .vc 0, false => by
    show sw9 _ _ _ _ _ _ _ _ _ 8 = _
    rw [s9_8]
    rw [bswF] <;> rfl
  | .vc 0, true => by
    show sw9 _ _ _ _ _ _ _ _ _ 8 = _
    rw [s9_8]
    rw [bswT] <;> rfl
  | .vc (_ + 1), false => by
    show sw9 _ _ _ _ _ _ _ _ _ 8 = _
    rw [s9_8]
    rw [bswF] <;> rfl
  | .vc (_ + 1), true => by
    show sw9 _ _ _ _ _ _ _ _ _ 8 = _
    rw [s9_8]
    rw [bswT] <;> rfl

theorem nJ3_ok (n k : Nat) (r : List Bool) : forall (s : St3) (b : Bool), nJ3 (tg3 s) (mm3 s) (tr (jj3 s)) (b :: r) = tr (jj3 (nx3 n k s b))
  | .af, false => by
    show sw9 _ _ _ _ _ _ _ _ _ 0 = _
    rw [s9_0] <;> rfl
  | .af, true => by
    show sw9 _ _ _ _ _ _ _ _ _ 0 = _
    rw [s9_0] <;> rfl
  | .af0, false => by
    show sw9 _ _ _ _ _ _ _ _ _ 1 = _
    rw [s9_1]
    cases k <;> rfl
  | .af0, true => by
    show sw9 _ _ _ _ _ _ _ _ _ 1 = _
    rw [s9_1] <;> rfl
  | .af1, false => by
    show sw9 _ _ _ _ _ _ _ _ _ 2 = _
    rw [s9_2] <;> rfl
  | .af1, true => by
    show sw9 _ _ _ _ _ _ _ _ _ 2 = _
    rw [s9_2] <;> rfl
  | .af10, false => by
    show sw9 _ _ _ _ _ _ _ _ _ 3 = _
    rw [s9_3] <;> rfl
  | .af10, true => by
    show sw9 _ _ _ _ _ _ _ _ _ 3 = _
    rw [s9_3] <;> rfl
  | .af11, false => by
    show sw9 _ _ _ _ _ _ _ _ _ 4 = _
    rw [s9_4] <;> rfl
  | .af11, true => by
    show sw9 _ _ _ _ _ _ _ _ _ 4 = _
    rw [s9_4] <;> rfl
  | .mdc, false => by
    show sw9 _ _ _ _ _ _ _ _ _ 5 = _
    rw [s9_5] <;> rfl
  | .mdc, true => by
    show sw9 _ _ _ _ _ _ _ _ _ 5 = _
    rw [s9_5] <;> rfl
  | .afl, false => by
    show sw9 _ _ _ _ _ _ _ _ _ 6 = _
    rw [s9_6] <;> rfl
  | .afl, true => by
    show sw9 _ _ _ _ _ _ _ _ _ 6 = _
    rw [s9_6] <;> rfl
  | .vr _ 0, false => by
    show sw9 _ _ _ _ _ _ _ _ _ 7 = _
    rw [s9_7]
    rw [bswF] <;> rfl
  | .vr _ 0, true => by
    show sw9 _ _ _ _ _ _ _ _ _ 7 = _
    rw [s9_7]
    rw [bswT]
    show msw _ _ _ 0 = _
    rw [msw0] <;> rfl
  | .vr _ 1, false => by
    show sw9 _ _ _ _ _ _ _ _ _ 7 = _
    rw [s9_7]
    rw [bswF] <;> rfl
  | .vr _ 1, true => by
    show sw9 _ _ _ _ _ _ _ _ _ 7 = _
    rw [s9_7]
    rw [bswT]
    show msw _ _ _ 1 = _
    rw [msw1] <;> rfl
  | .vr _ (m + 2), false => by
    show sw9 _ _ _ _ _ _ _ _ _ 7 = _
    rw [s9_7]
    rw [bswF] <;> rfl
  | .vr _ (m + 2), true => by
    show sw9 _ _ _ _ _ _ _ _ _ 7 = _
    rw [s9_7]
    rw [bswT]
    show msw _ _ _ (m + 2) = _
    rw [msw2] <;> rfl
  | .vc 0, false => by
    show sw9 _ _ _ _ _ _ _ _ _ 8 = _
    rw [s9_8] <;> rfl
  | .vc 0, true => by
    show sw9 _ _ _ _ _ _ _ _ _ 8 = _
    rw [s9_8] <;> rfl
  | .vc (_ + 1), false => by
    show sw9 _ _ _ _ _ _ _ _ _ 8 = _
    rw [s9_8] <;> rfl
  | .vc (_ + 1), true => by
    show sw9 _ _ _ _ _ _ _ _ _ 8 = _
    rw [s9_8] <;> rfl

theorem nM3_ok (n k : Nat) (r : List Bool) : forall (s : St3) (b : Bool),
    nM3 (tg3 s) k (mm3 s) (tr (mm3 s)) (tr n) (tr k) (b :: r) = tr (mm3 (nx3 n k s b))
  | .af, false => by
    show sw9 _ _ _ _ _ _ _ _ _ 0 = _
    rw [s9_0] <;> rfl
  | .af, true => by
    show sw9 _ _ _ _ _ _ _ _ _ 0 = _
    rw [s9_0] <;> rfl
  | .af0, false => by
    show sw9 _ _ _ _ _ _ _ _ _ 1 = _
    rw [s9_1]
    rw [bswF]
    cases k with
    | zero => exact sel_le _ _ 0 0 (Nat.le_refl 0)
    | succ k => exact sel_gt _ _ _ 0 (Nat.zero_lt_succ k)
  | .af0, true => by
    show sw9 _ _ _ _ _ _ _ _ _ 1 = _
    rw [s9_1]
    rw [bswT] <;> rfl
  | .af1, false => by
    show sw9 _ _ _ _ _ _ _ _ _ 2 = _
    rw [s9_2] <;> rfl
  | .af1, true => by
    show sw9 _ _ _ _ _ _ _ _ _ 2 = _
    rw [s9_2] <;> rfl
  | .af10, false => by
    show sw9 _ _ _ _ _ _ _ _ _ 3 = _
    rw [s9_3] <;> rfl
  | .af10, true => by
    show sw9 _ _ _ _ _ _ _ _ _ 3 = _
    rw [s9_3] <;> rfl
  | .af11, false => by
    show sw9 _ _ _ _ _ _ _ _ _ 4 = _
    rw [s9_4] <;> rfl
  | .af11, true => by
    show sw9 _ _ _ _ _ _ _ _ _ 4 = _
    rw [s9_4] <;> rfl
  | .mdc, false => by
    show sw9 _ _ _ _ _ _ _ _ _ 5 = _
    rw [s9_5] <;> rfl
  | .mdc, true => by
    show sw9 _ _ _ _ _ _ _ _ _ 5 = _
    rw [s9_5] <;> rfl
  | .afl, false => by
    show sw9 _ _ _ _ _ _ _ _ _ 6 = _
    rw [s9_6] <;> rfl
  | .afl, true => by
    show sw9 _ _ _ _ _ _ _ _ _ 6 = _
    rw [s9_6] <;> rfl
  | .vr _ 0, false => by
    show sw9 _ _ _ _ _ _ _ _ _ 7 = _
    rw [s9_7]
    rw [bswF] <;> rfl
  | .vr _ 0, true => by
    show sw9 _ _ _ _ _ _ _ _ _ 7 = _
    rw [s9_7]
    rw [bswT]
    show msw _ _ _ 0 = _
    rw [msw0] <;> rfl
  | .vr _ 1, false => by
    show sw9 _ _ _ _ _ _ _ _ _ 7 = _
    rw [s9_7]
    rw [bswF] <;> rfl
  | .vr _ 1, true => by
    show sw9 _ _ _ _ _ _ _ _ _ 7 = _
    rw [s9_7]
    rw [bswT]
    show msw _ _ _ 1 = _
    rw [msw1] <;> rfl
  | .vr _ (m + 2), false => by
    show sw9 _ _ _ _ _ _ _ _ _ 7 = _
    rw [s9_7]
    rw [bswF] <;> rfl
  | .vr _ (m + 2), true => by
    show sw9 _ _ _ _ _ _ _ _ _ 7 = _
    rw [s9_7]
    rw [bswT]
    show msw _ _ _ (m + 2) = _
    rw [msw2] <;> rfl
  | .vc 0, false => by
    show sw9 _ _ _ _ _ _ _ _ _ 8 = _
    rw [s9_8]
    rw [bswF] <;> rfl
  | .vc 0, true => by
    show sw9 _ _ _ _ _ _ _ _ _ 8 = _
    rw [s9_8]
    rw [bswT] <;> rfl
  | .vc (_ + 1), false => by
    show sw9 _ _ _ _ _ _ _ _ _ 8 = _
    rw [s9_8]
    rw [bswF] <;> rfl
  | .vc (c + 1), true => by
    show sw9 _ _ _ _ _ _ _ _ _ 8 = _
    rw [s9_8]
    rw [bswT]
    show dp 1 (true :: tr c) = tr c
    exact dp1c true (tr c)

theorem nE3_ok (k : Nat) (a r : List Bool) : forall (s : St3) (b : Bool), nE3 (tg3 s) (jj3 s) (mm3 s) k a (b :: r) = em3 k a s b
  | .af, false => by
    show sw9 _ _ _ _ _ _ _ _ _ 0 = _
    rw [s9_0] <;> rfl
  | .af, true => by
    show sw9 _ _ _ _ _ _ _ _ _ 0 = _
    rw [s9_0] <;> rfl
  | .af0, false => by
    show sw9 _ _ _ _ _ _ _ _ _ 1 = _
    rw [s9_1]
    rw [bswF]
    cases k with
    | zero => exact sel_le _ _ 0 0 (Nat.le_refl 0)
    | succ k => exact sel_gt _ _ _ 0 (Nat.zero_lt_succ k)
  | .af0, true => by
    show sw9 _ _ _ _ _ _ _ _ _ 1 = _
    rw [s9_1]
    rw [bswT] <;> rfl
  | .af1, false => by
    show sw9 _ _ _ _ _ _ _ _ _ 2 = _
    rw [s9_2] <;> rfl
  | .af1, true => by
    show sw9 _ _ _ _ _ _ _ _ _ 2 = _
    rw [s9_2] <;> rfl
  | .af10, false => by
    show sw9 _ _ _ _ _ _ _ _ _ 3 = _
    rw [s9_3]
    rw [bswF] <;> rfl
  | .af10, true => by
    show sw9 _ _ _ _ _ _ _ _ _ 3 = _
    rw [s9_3]
    rw [bswT] <;> rfl
  | .af11, false => by
    show sw9 _ _ _ _ _ _ _ _ _ 4 = _
    rw [s9_4]
    rw [bswF] <;> rfl
  | .af11, true => by
    show sw9 _ _ _ _ _ _ _ _ _ 4 = _
    rw [s9_4]
    rw [bswT] <;> rfl
  | .mdc, false => by
    show sw9 _ _ _ _ _ _ _ _ _ 5 = _
    rw [s9_5]
    rw [bswF] <;> rfl
  | .mdc, true => by
    show sw9 _ _ _ _ _ _ _ _ _ 5 = _
    rw [s9_5]
    rw [bswT] <;> rfl
  | .afl, false => by
    show sw9 _ _ _ _ _ _ _ _ _ 6 = _
    rw [s9_6]
    rw [bswF] <;> rfl
  | .afl, true => by
    show sw9 _ _ _ _ _ _ _ _ _ 6 = _
    rw [s9_6]
    rw [bswT] <;> rfl
  | .vr _ 0, false => by
    show sw9 _ _ _ _ _ _ _ _ _ 7 = _
    rw [s9_7]
    rw [bswF]
    show msw _ _ _ 0 = _
    rw [msw0] <;> rfl
  | .vr _ 0, true => by
    show sw9 _ _ _ _ _ _ _ _ _ 7 = _
    rw [s9_7]
    rw [bswT]
    show msw _ _ _ 0 = _
    rw [msw0] <;> rfl
  | .vr _ 1, false => by
    show sw9 _ _ _ _ _ _ _ _ _ 7 = _
    rw [s9_7]
    rw [bswF]
    show msw _ _ _ 1 = _
    rw [msw1]
    rw [ccE_ok] <;> rfl
  | .vr _ 1, true => by
    show sw9 _ _ _ _ _ _ _ _ _ 7 = _
    rw [s9_7]
    rw [bswT]
    show msw _ _ _ 1 = _
    rw [msw1] <;> rfl
  | .vr _ (m + 2), false => by
    show sw9 _ _ _ _ _ _ _ _ _ 7 = _
    rw [s9_7]
    rw [bswF]
    show msw _ _ _ (m + 2) = _
    rw [msw2]
    rw [ccE_ok] <;> rfl
  | .vr _ (m + 2), true => by
    show sw9 _ _ _ _ _ _ _ _ _ 7 = _
    rw [s9_7]
    rw [bswT]
    show msw _ _ _ (m + 2) = _
    rw [msw2] <;> rfl
  | .vc 0, false => by
    show sw9 _ _ _ _ _ _ _ _ _ 8 = _
    rw [s9_8]
    rw [bswF] <;> rfl
  | .vc 0, true => by
    show sw9 _ _ _ _ _ _ _ _ _ 8 = _
    rw [s9_8]
    rw [bswT]
    show msw _ _ _ 0 = _
    rw [msw0] <;> rfl
  | .vc (_ + 1), false => by
    show sw9 _ _ _ _ _ _ _ _ _ 8 = _
    rw [s9_8]
    rw [bswF] <;> rfl
  | .vc (c + 1), true => by
    show sw9 _ _ _ _ _ _ _ _ _ 8 = _
    rw [s9_8]
    rw [bswT]
    show msw _ _ _ (c + 1) = _
    rw [mswS] <;> rfl

/-- the step on encoded states. -/
def gT3 (z : List Bool) : List Bool :=
  selE z (mk8 (nTag3 (q0 z).length (q4 z).length (q2 z).length (q6 z)) (nJ3 (q0 z).length (q2 z).length (q1 z) (q6 z))
    (nM3 (q0 z).length (q4 z).length (q2 z).length (q2 z) (q3 z) (q4 z) (q6 z)) (q3 z) (q4 z) (q5 z) (dp 1 (q6 z))
    (q7 z ++ nE3 (q0 z).length (q1 z).length (q2 z).length (q4 z).length (q5 z) (q6 z)))
    (q6 z).length 0

/-- **One step on a state with a nonempty rest.** -/
theorem gT3_ok (n k : Nat) (a : List Bool) (s : St3) (b : Bool) (r o : List Bool) :
    gT3 (mk8 (tr (tg3 s)) (tr (jj3 s)) (tr (mm3 s)) (tr n) (tr k) a (b :: r) o) =
      mk8 (tr (tg3 (nx3 n k s b))) (tr (jj3 (nx3 n k s b))) (tr (mm3 (nx3 n k s b))) (tr n) (tr k) a r (o ++ em3 k a s b) := by
  have h := pj8 (tr (tg3 s)) (tr (jj3 s)) (tr (mm3 s)) (tr n) (tr k) a (b :: r) o
  unfold gT3
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2]
  rw [sel_gt _ _ (b :: r).length 0 (Nat.zero_lt_succ r.length)]
  rw [Found.Owf147.tr_len (tg3 s), Found.Owf147.tr_len (jj3 s), Found.Owf147.tr_len (mm3 s), Found.Owf147.tr_len k]
  rw [nTag3_ok n k r s b, nJ3_ok n k r s b, nM3_ok n k r s b, nE3_ok k a r s b, dp1c b r]

/-- a state with an empty rest is fixed. -/
theorem gT3_nil (t j m nn kk a o : List Bool) : gT3 (mk8 t j m nn kk a [] o) = mk8 t j m nn kk a [] o := by
  unfold gT3
  rw [(pj8 t j m nn kk a [] o).2.2.2.2.2.2.1]
  exact sel_le _ _ 0 0 (Nat.le_refl 0)

end Found.Pnp2956

#print axioms Found.Pnp2956.pj8
#print axioms Found.Pnp2956.s9_0
#print axioms Found.Pnp2956.s9_1
#print axioms Found.Pnp2956.s9_2
#print axioms Found.Pnp2956.s9_3
#print axioms Found.Pnp2956.s9_4
#print axioms Found.Pnp2956.s9_5
#print axioms Found.Pnp2956.s9_6
#print axioms Found.Pnp2956.s9_7
#print axioms Found.Pnp2956.s9_8
#print axioms Found.Pnp2956.mswS
#print axioms Found.Pnp2956.nTag3_ok
#print axioms Found.Pnp2956.nJ3_ok
#print axioms Found.Pnp2956.nM3_ok
#print axioms Found.Pnp2956.nE3_ok
#print axioms Found.Pnp2956.gT3_ok
#print axioms Found.Pnp2956.gT3_nil
