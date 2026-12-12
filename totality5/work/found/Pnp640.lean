/-
  T330 piece 640. found/Pnp640 -- adding two binary numbers is computed (route W, algorithmic
  side: summing the counts of the leaves of the computation tree).

  The loop state enc a (enc y (enc (1^j) [])) holds the sum so far a, the bits y still to add and
  the position j. One step (gA) adds 2^j to a (Pnp627.addF) when the head bit of y is 1, drops the
  head and moves to j + 1. It is computed on these states (cf_gA). |y| steps from a = x, j = 0
  give addB x y with value val x + val y (val_addB), and the loop as a map of enc x (enc y []) is
  computed (cf_addBF, addBF_val).
    * stA, gA, addBits, SA, RA, addBF, BA;
    * gA_gen, a_t, a_f, a_n, len_inc, e_l, len_addP, e_v0, e_v1, addBits_val, e_j, iter_A, e_b, iter_formA, sa_e, sa_e2, sa_e3, cf_gA, ra_e, ra_e2, ln0, k4, lx, cf_addBF, addBF_eq, addBF_val.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp627

namespace Found.Pnp640

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf1 (beqL)
open Found.Owf37 (tk dp)
open Found.Owf140 (enc_len)
open Found.Owf147 (tr_len)
open Found.Owf215 (iterL)
open Found.Owf305 (bitv)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono cf_id cf_pair IsE IsE2 fE sE cf_fst fE_enc sE_enc)
open Found.Owf221 (IsE3 cf_snd cf_third)
open Found.Owf222 (cf_nil cf_len)
open Found.Owf229 (cf_iterG)
open Found.Owf274 (cf_app2 cf_one cf_cons2)
open Found.Owf275 (cf_tk2 cf_dp2)
open Found.Owf283 (cf_selS)
open Found.Owf310 (cf_eq2)
open Found.Pnp238 (len_app')
open Found.Pnp241 (selE sel_le sel_gt)
open Found.Pnp258 (tr_add)
open Found.Pnp611 (val inc addP)
open Found.Pnp622 (tk1 dp1)
open Found.Pnp627 (PA addF cf_addF addF_val)

def stA (a y : List Bool) (j : Nat) : List Bool := enc a (enc y (enc (tr j) []))

def gA (z : List Bool) : List Bool :=
  enc (selE (fE z) (addF (enc (fE (sE (sE z))) (enc (fE z) []))) (tr (bitv (beqL (tk 1 (fE (sE z))) (tr 1)))).length 0)
    (enc (dp 1 (fE (sE z))) (enc (fE (sE (sE z)) ++ tr 1) []))

/-- The sum, bit by bit. -/
def addBits : List Bool -> List Bool -> Nat -> List Bool
  | a, [], _ => a
  | a, true :: y, j => addBits (addP j a) y (j + 1)
  | a, false :: y, j => addBits a y (j + 1)

theorem gA_gen (a y J : List Bool) :
    gA (enc a (enc y (enc J []))) =
      enc (selE a (addF (enc J (enc a []))) (tr (bitv (beqL (tk 1 y) (tr 1)))).length 0) (enc (dp 1 y) (enc (J ++ tr 1) [])) := by
  show enc (selE (fE (enc a (enc y (enc J [])))) (addF (enc (fE (sE (sE (enc a (enc y (enc J []))))))
      (enc (fE (enc a (enc y (enc J [])))) [])))
      (tr (bitv (beqL (tk 1 (fE (sE (enc a (enc y (enc J [])))))) (tr 1)))).length 0)
    (enc (dp 1 (fE (sE (enc a (enc y (enc J []))))))
      (enc (fE (sE (sE (enc a (enc y (enc J []))))) ++ tr 1) [])) = _
  rw [sE_enc, sE_enc, fE_enc, fE_enc, fE_enc]

theorem a_t (a y : List Bool) (j : Nat) : gA (stA a (true :: y) j) = stA (addP j a) y (j + 1) := by
  show gA (enc a (enc (true :: y) (enc (tr j) []))) = _
  rw [gA_gen, tk1, dp1, addF_val, tr_add]
  have h : selE a (addP j a) (tr (bitv (beqL [true] (tr 1)))).length 0 = addP j a := sel_gt _ _ 1 0 (Nat.succ_pos 0)
  rw [h]
  try rfl

theorem a_f (a y : List Bool) (j : Nat) : gA (stA a (false :: y) j) = stA a y (j + 1) := by
  show gA (enc a (enc (false :: y) (enc (tr j) []))) = _
  rw [gA_gen, tk1, dp1, addF_val, tr_add]
  have h : selE a (addP j a) (tr (bitv (beqL [false] (tr 1)))).length 0 = a := sel_le _ _ 0 0 (Nat.le_refl 0)
  rw [h]
  try rfl

theorem a_n (a : List Bool) (j : Nat) : gA (stA a [] j) = stA a [] (j + 1) := by
  show gA (enc a (enc [] (enc (tr j) []))) = _
  rw [gA_gen, tr_add]
  have h : selE a (addF (enc (tr j) (enc a []))) (tr (bitv (beqL (tk 1 []) (tr 1)))).length 0 = a :=
    sel_le _ _ 0 0 (Nat.le_refl 0)
  rw [h]
  try rfl

theorem len_inc : forall a : List Bool, (inc a).length <= a.length + 1
  | [] => Nat.le_refl 1
  | false :: _ => Nat.le_succ _
  | true :: bs => Nat.succ_le_succ (len_inc bs)

theorem e_l (B j : Nat) : B + 1 + (j + 1) + 1 = B + j + 1 + 1 + 1 := by lib_nat

theorem len_addP : forall (j : Nat) (a : List Bool), (addP j a).length <= a.length + j + 1
  | 0, a => len_inc a
  | j + 1, [] => Nat.succ_le_succ (len_addP j [])
  | j + 1, _ :: bs => by
    show (addP j bs).length + 1 <= bs.length + 1 + (j + 1) + 1
    rw [e_l]
    exact Nat.succ_le_succ (Nat.le_trans (len_addP j bs) (Nat.le_succ _))

theorem e_v0 (A V P : Nat) : A + (0 + 2 * V) * P = A + V * (P * 2) := by lib_nat
theorem e_v1 (A V P : Nat) : A + P + V * (P * 2) = A + (1 + 2 * V) * P := by lib_nat

theorem addBits_val : forall (a y : List Bool) (j : Nat), val (addBits a y j) = val a + val y * 2 ^ j
  | a, [], j => by
    show val a = val a + 0 * 2 ^ j
    rw [Nat.zero_mul]
    exact (Nat.add_zero _).symm
  | a, true :: y, j => by
    show val (addBits (addP j a) y (j + 1)) = val a + (1 + 2 * val y) * 2 ^ j
    rw [addBits_val (addP j a) y (j + 1), Found.Pnp611.val_addP]
    exact e_v1 (val a) (val y) (2 ^ j)
  | a, false :: y, j => by
    show val (addBits a y (j + 1)) = val a + (0 + 2 * val y) * 2 ^ j
    rw [addBits_val a y (j + 1), e_v0]
    rfl

theorem e_j (j l : Nat) : j + 1 + l = j + (l + 1) := by lib_nat

/-- |y| steps add y to a. -/
theorem iter_A : forall (y a : List Bool) (j : Nat), iterL gA y.length (stA a y j) = stA (addBits a y j) [] (j + y.length)
  | [], _, _ => rfl
  | true :: y, a, j => by
    show iterL gA y.length (gA (stA a (true :: y) j)) = stA (addBits (addP j a) y (j + 1)) [] (j + (y.length + 1))
    rw [a_t, iter_A y (addP j a) (j + 1), e_j]
  | false :: y, a, j => by
    show iterL gA y.length (gA (stA a (false :: y) j)) = stA (addBits a y (j + 1)) [] (j + (y.length + 1))
    rw [a_f, iter_A y a (j + 1), e_j]

theorem e_b (A j i : Nat) : A + (i + 1) * (j + (i + 1) + 1) = A + j + 1 + i * (j + 1 + i + 1) + (i + 1) := by lib_nat

theorem iter_formA : forall (i : Nat) (a y : List Bool) (j : Nat),
    Exists fun a' => Exists fun y' => iterL gA i (stA a y j) = stA a' y' (j + i) /\
      a'.length <= a.length + i * (j + i + 1) /\ y'.length <= y.length
  | 0, a, y, j => ⟨a, y, rfl, Nat.le_of_eq ((Nat.add_zero _).symm.trans (congrArg (a.length + ·) (Nat.zero_mul _).symm)), Nat.le_refl _⟩
  | i + 1, a, y, j => by
    have step : Exists fun a1 => Exists fun y1 => gA (stA a y j) = stA a1 y1 (j + 1) /\
        a1.length <= a.length + j + 1 /\ y1.length <= y.length := by
      cases y with
      | nil => exact ⟨a, [], a_n a j, Nat.le_trans (Nat.le_add_right _ j) (Nat.le_succ _), Nat.le_refl 0⟩
      | cons c y0 =>
        cases c with
        | true => exact ⟨addP j a, y0, a_t a y0 j, len_addP j a, Nat.le_succ _⟩
        | false => exact ⟨a, y0, a_f a y0 j, Nat.le_trans (Nat.le_add_right _ j) (Nat.le_succ _), Nat.le_succ _⟩
    have ⟨a1, y1, e1, h1, h2⟩ := step
    have ⟨a', y', e, h3, h4⟩ := iter_formA i a1 y1 (j + 1)
    refine ⟨a', y', ?_, ?_, Nat.le_trans h4 h2⟩
    · show iterL gA i (gA (stA a y j)) = _
      rw [e1, e]
      rw [e_j]
    · rw [e_b]
      exact Nat.le_trans h3 (Nat.le_trans (Nat.add_le_add_right h1 _) (Nat.le_add_right _ _))

def SA (z : List Bool) : Prop := Exists fun a => Exists fun y => Exists fun j => z = stA a y j

theorem sa_e (z : List Bool) (h : SA z) : IsE z := by
  have ⟨a, y, j, hz⟩ := h
  exact ⟨a, _, hz⟩

theorem sa_e2 (z : List Bool) (h : SA z) : IsE2 z := by
  have ⟨a, y, j, hz⟩ := h
  exact ⟨a, y, _, hz⟩

theorem sa_e3 (z : List Bool) (h : SA z) : IsE3 z := by
  have ⟨a, y, j, hz⟩ := h
  exact ⟨a, y, _, [], hz⟩

theorem cf_gA : CompF SA gA := by
  have cA : CompF SA fE := cf_mono IsE SA fE cf_fst sa_e
  have cY : CompF SA (fun z => fE (sE z)) := cf_mono IsE2 SA _ cf_snd sa_e2
  have cJ : CompF SA (fun z => fE (sE (sE z))) := cf_mono IsE3 SA _ cf_third sa_e3
  have cAd : CompF SA (fun z => addF (enc (fE (sE (sE z))) (enc (fE z) []))) :=
    cf_comp SA PA _ addF (cf_pair SA _ _ cJ cA) cf_addF (fun z h => by
      have ⟨a, y, j, hz⟩ := h
      rw [hz]
      show PA (enc (fE (sE (sE (enc a (enc y (enc (tr j) [])))))) (enc (fE (enc a (enc y (enc (tr j) [])))) []))
      rw [sE_enc, sE_enc, fE_enc, fE_enc]
      exact ⟨j, a, rfl⟩)
  have cT1 : CompF SA (fun z => tk 1 (fE (sE z))) := cf_tk2 SA (fun _ => tr 1) _ (cf_one SA) cY (fun _ => 1) (fun _ _ => rfl)
  have cB : CompF SA (fun z => tr (bitv (beqL (tk 1 (fE (sE z))) (tr 1)))) := cf_eq2 SA _ _ cT1 (cf_one SA)
  have cBL : CompF SA (fun z => tr (tr (bitv (beqL (tk 1 (fE (sE z))) (tr 1)))).length) :=
    cf_comp SA (fun _ => True) _ (fun y => tr y.length) cB (cf_len _) (fun _ _ => True.intro)
  have cS := cf_selS SA fE _ _ (fun _ => 0) cA cAd cBL (cf_nil SA)
  have cD : CompF SA (fun z => dp 1 (fE (sE z))) := cf_dp2 SA (fun _ => tr 1) _ (cf_one SA) cY (fun _ => 1) (fun _ _ => rfl)
  exact cf_ext SA _ _ (cf_cons2 SA _ _ cS (cf_cons2 SA _ _ cD (cf_cons2 SA _ _ (cf_app2 SA _ _ cJ (cf_one SA)) (cf_nil SA))))
    (fun _ _ => rfl)

def RA (z : List Bool) : Prop := Exists fun x => Exists fun y => z = enc x (enc y [])

def addBF (z : List Bool) : List Bool := fE (iterL gA (fE (sE z)).length (enc (fE z) (enc (fE (sE z)) (enc [] []))))

theorem ra_e (z : List Bool) (h : RA z) : IsE z := by
  have ⟨x, y, hz⟩ := h
  exact ⟨x, _, hz⟩

theorem ra_e2 (z : List Bool) (h : RA z) : IsE2 z := by
  have ⟨x, y, hz⟩ := h
  exact ⟨x, y, [], hz⟩

theorem ln0 : ([] : List Bool).length = 0 := rfl

theorem k4 (A Y J : Nat) : A + A + 2 + (Y + Y + 2 + (J + J + 2 + 0)) = 2 * A + 2 + (2 * Y + 2 + (2 * J + 2 + 0)) := by lib_nat

theorem lx (x y : List Bool) : x.length <= (enc x (enc y [])).length /\ y.length <= (enc x (enc y [])).length := by
  rw [enc_len, enc_len]
  refine ⟨Nat.le_trans (Nat.le_add_right x.length x.length)
    (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ _)), ?_⟩
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_right y.length y.length)
    (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ _))) (Nat.le_add_left _ _)

/-- The bound on the states, as a polynomial in the input length. -/
def BA : PE := .add (.add (.mul (.c 2) (.add .x (.mul .x (.add .x (.c 1))))) (.c 2))
  (.add (.add (.mul (.c 2) .x) (.c 2)) (.add (.add (.mul (.c 2) .x) (.c 2)) (.c 0)))

theorem cf_addBF : CompF RA addBF := by
  have cI : CompF RA (fun z => iterL gA (fE (sE z)).length (enc (fE z) (enc (fE (sE z)) (enc [] [])))) := by
    refine cf_iterG RA SA gA (fun z => enc (fE z) (enc (fE (sE z)) (enc [] [])))
      (fun z => tr (fE (sE z)).length) (fun z => (fE (sE z)).length) cf_gA
      (cf_cons2 _ _ _ (cf_mono IsE RA fE cf_fst ra_e) (cf_cons2 _ _ _ (cf_mono IsE2 RA _ cf_snd ra_e2)
        (cf_cons2 _ _ _ (cf_nil _) (cf_nil _))))
      (cf_comp RA (fun _ => True) _ (fun y => tr y.length) (cf_mono IsE2 RA _ cf_snd ra_e2) (cf_len _) (fun _ _ => True.intro))
      (fun _ _ => rfl) BA ?_
    intro z hz i hi
    have ⟨x, y, ez⟩ := hz
    have ⟨lxx, lyy⟩ := lx x y
    rw [ez] at hi
    rw [ez]
    have hi' : i < y.length := by
      have e : (fE (sE (enc x (enc y [])))) = y := by rw [sE_enc, fE_enc]
      rw [e] at hi
      exact hi
    have e0 : enc (fE (enc x (enc y []))) (enc (fE (sE (enc x (enc y [])))) (enc [] [])) = stA x y 0 := by
      rw [sE_enc, fE_enc, fE_enc]
      rfl
    rw [e0]
    have ⟨a', y', e, h1, h2⟩ := iter_formA i x y 0
    rw [e]
    refine ⟨⟨a', y', 0 + i, rfl⟩, ?_⟩
    generalize hL : (enc x (enc y [])).length = L at lxx lyy
    show (enc a' (enc y' (enc (tr (0 + i)) []))).length <= _
    rw [enc_len, enc_len, enc_len, tr_len, ln0, k4]
    have hiL : 0 + i <= L := Nat.le_trans (Nat.le_of_eq (Nat.zero_add i)) (Nat.le_trans (Nat.le_of_lt hi') lyy)
    have ha : a'.length <= L + L * (L + 1) :=
      Nat.le_trans h1 (Nat.add_le_add lxx (Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt (Nat.lt_of_lt_of_le hi' lyy)) (Nat.le_refl _))
        (Nat.succ_le_succ hiL)))
    show 2 * a'.length + 2 + (2 * y'.length + 2 + (2 * (0 + i) + 2 + 0)) <=
      2 * (L + L * (L + 1)) + 2 + (2 * L + 2 + (2 * L + 2 + 0))
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 ha) 2)
      (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_trans h2 lyy)) 2)
        (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hiL) 2) 0))
  exact cf_comp RA IsE _ fE cI cf_fst (fun z h => by
    have ⟨x, y, hz⟩ := h
    rw [hz]
    show IsE (iterL gA (fE (sE (enc x (enc y [])))).length (enc (fE (enc x (enc y []))) (enc (fE (sE (enc x (enc y [])))) (enc [] []))))
    rw [sE_enc, fE_enc, fE_enc]
    show IsE (iterL gA y.length (stA x y 0))
    rw [iter_A]
    exact ⟨_, _, rfl⟩)

/-- The loop gives addBits. -/
theorem addBF_eq (x y : List Bool) : addBF (enc x (enc y [])) = addBits x y 0 := by
  show fE (iterL gA (fE (sE (enc x (enc y [])))).length (enc (fE (enc x (enc y []))) (enc (fE (sE (enc x (enc y [])))) (enc [] [])))) = _
  rw [sE_enc, fE_enc, fE_enc]
  show fE (iterL gA y.length (stA x y 0)) = _
  rw [iter_A]
  exact fE_enc _ _

/-- The value: the sum in binary. -/
theorem addBF_val (x y : List Bool) : val (addBF (enc x (enc y []))) = val x + val y := by
  show val (fE (iterL gA (fE (sE (enc x (enc y [])))).length (enc (fE (enc x (enc y []))) (enc (fE (sE (enc x (enc y [])))) (enc [] []))))) = _
  rw [sE_enc, fE_enc, fE_enc]
  show val (fE (iterL gA y.length (stA x y 0))) = _
  rw [iter_A]
  show val (fE (enc (addBits x y 0) _)) = _
  rw [fE_enc, addBits_val]
  exact congrArg (val x + ·) (Nat.mul_one (val y))

end Found.Pnp640

#print axioms Found.Pnp640.gA_gen
#print axioms Found.Pnp640.a_t
#print axioms Found.Pnp640.a_f
#print axioms Found.Pnp640.a_n
#print axioms Found.Pnp640.len_inc
#print axioms Found.Pnp640.e_l
#print axioms Found.Pnp640.len_addP
#print axioms Found.Pnp640.e_v0
#print axioms Found.Pnp640.e_v1
#print axioms Found.Pnp640.addBits_val
#print axioms Found.Pnp640.e_j
#print axioms Found.Pnp640.iter_A
#print axioms Found.Pnp640.e_b
#print axioms Found.Pnp640.iter_formA
#print axioms Found.Pnp640.sa_e
#print axioms Found.Pnp640.sa_e2
#print axioms Found.Pnp640.sa_e3
#print axioms Found.Pnp640.cf_gA
#print axioms Found.Pnp640.ra_e
#print axioms Found.Pnp640.ra_e2
#print axioms Found.Pnp640.ln0
#print axioms Found.Pnp640.k4
#print axioms Found.Pnp640.lx
#print axioms Found.Pnp640.cf_addBF
#print axioms Found.Pnp640.addBF_eq
#print axioms Found.Pnp640.addBF_val
