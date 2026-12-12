/-
  T330 piece 305. found/Pnp305 -- the pin-clause generator near the input (route W, step W4c (2)).

  A pin index carries the cell j and the bit b in unary: the generator input is
  w = enc (tr L1) (enc x (enc (tr j) (tr b))). One program computes the five features fp x j of
  Pnp304 from x and tr j (unary comparisons and drops: dp_tr, bit_lt, bit_nth, beq_tr), looks up
  pinB in a fixed table (Pnp271), and writes the unit clause [(value, (0, (j, b)))] with width
  L1 + 1 (gpin_val, cf_gpin). With pin_formula this is the pin of the start row.
    * bitOf, tk0, bitOf_cons, bitOf_len, dp0, beq_tr, dp_tr, bit_lt, bit_nth, bit_beq, PinP, Xf, Jf, Bf, pF, TB5, gpin,
      pF_val, gpin_val, cf_gpin.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp304

namespace Found.Pnp305

open Found.Pnp4 (enc)
open Found.Pnp7 (nthd)
open Found.Pnp9 (pow2 V)
open Found.Pnp23 (tr)
open Found.Owf20 (zs)
open Found.Owf37 (tk dp)
open Found.Owf147 (tr_len)
open Found.Owf219 (CompF fE sE fE_enc sE_enc cf_comp cf_ext cf_mono IsE)
open Found.Owf222 (cf_len)
open Found.Owf274 (cf_one cf_cons2 cf_app2)
open Found.Owf275 (cf_tk2 cf_dp2)
open Found.Owf295 (val)
open Found.Owf305 (bitv)
open Found.Owf308 (binB)
open Found.Owf1 (beqL)
open Found.Pnp253 (trk)
open Found.Pnp270 (encCl)
open Found.Pnp271 (cf_const tblT cf_look look_val)
open Found.Pnp272 (cmpl cf_cmpl)
open Found.Pnp299 (zs_cmpl)
open Found.Pnp300 (oneL)
open Found.Pnp303 (cf_binU enc_fst_le)
open Found.Pnp304 (ltB subT subT_zero fp pinB)

/-- The first bit of a word, false for the empty word, as a one-bit word. -/
def bitOf (u : List Bool) : List Bool := tk 1 (u ++ [false])

theorem tk0 : forall l : List Bool, tk 0 l = []
  | [] => rfl
  | _ :: _ => rfl

theorem bitOf_cons (h : Bool) (t : List Bool) : bitOf (h :: t) = [h] := by
  show h :: tk 0 (t ++ [false]) = [h]
  rw [tk0]

theorem bitOf_len : forall u : List Bool, (bitOf u).length = 1
  | [] => rfl
  | h :: t => by rw [bitOf_cons]; rfl

theorem beq_tr : forall a c : Nat, beqL (tr a) (tr c) = Nat.beq a c
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | a + 1, c + 1 => beq_tr a c

theorem dp0 : forall u : List Bool, dp 0 u = u
  | [] => rfl
  | _ :: _ => rfl

theorem dp_tr : forall n j : Nat, dp j (tr n) = tr (subT n j)
  | n, 0 => by rw [dp0, subT_zero]
  | 0, _ + 1 => rfl
  | n + 1, j + 1 => dp_tr n j

theorem bit_lt : forall n j : Nat, bitOf (tr (subT n j)) = [ltB j n]
  | 0, 0 => rfl
  | n + 1, 0 => bitOf_cons true (tr n)
  | 0, _ + 1 => rfl
  | n + 1, j + 1 => bit_lt n j

theorem bit_nth : forall (x : List Bool) (i : Nat), bitOf (dp i x) = [nthd x i]
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | h :: t, 0 => bitOf_cons h t
  | _ :: l, i + 1 => bit_nth l i

theorem bit_beq (b : Bool) : bitOf (tr (bitv b)) = [b] := by
  cases b <;> rfl

/-- The pin-index inputs, with the bit below K. -/
def PinP (K : Nat) (w : List Bool) : Prop :=
  Exists fun L1 => Exists fun x => Exists fun j => Exists fun b =>
    w = enc (tr L1) (enc x (enc (tr j) (tr b))) /\ b < K

def Xf (w : List Bool) : List Bool := fE (sE w)
def Jf (w : List Bool) : List Bool := fE (sE (sE w))
def Bf (w : List Bool) : List Bool := sE (sE (sE w))

def pF (w : List Bool) : List Bool :=
  bitOf (tr (bitv (beqL (Jf w) []))) ++ (bitOf (tr (bitv (beqL (Jf w) [true]))) ++
    (bitOf (tr (bitv (beqL (Jf w) [true, true]))) ++
      (bitOf (dp (Jf w).length ([true, true] ++ tr (Xf w).length)) ++
        bitOf (dp (dp (Jf w).length ([true] ++ tr (Xf w).length)).length (Xf w)))))

section
variable (m R K : Nat) (q : List Bool)

/-- The table of pinB on five-bit patterns. -/
def TB5 : List Bool := tblT (pinB m R q) 5 K 0 (pow2 5)

/-- The pin-clause generator. -/
def gpin (w : List Bool) : List Bool :=
  enc (enc (tk 1 (dp (K * val (pF w) + (Bf w).length) (TB5 m R K q))) (enc (cmpl (oneL w))
    (enc (binB ((fE w).length + 1) (Jf w).length) (Bf w)))) [] ++ []

end

theorem pF_val (L1 j b : Nat) (x : List Bool) : pF (enc (tr L1) (enc x (enc (tr j) (tr b)))) = fp x j := by
  have ex : Xf (enc (tr L1) (enc x (enc (tr j) (tr b)))) = x := by
    show fE (sE (enc (tr L1) (enc x (enc (tr j) (tr b))))) = x
    rw [sE_enc, fE_enc]
  have ej : Jf (enc (tr L1) (enc x (enc (tr j) (tr b)))) = tr j := by
    show fE (sE (sE (enc (tr L1) (enc x (enc (tr j) (tr b)))))) = tr j
    rw [sE_enc, sE_enc, fE_enc]
  unfold pF
  rw [ex, ej, tr_len]
  show bitOf (tr (bitv (beqL (tr j) (tr 0)))) ++ (bitOf (tr (bitv (beqL (tr j) (tr 1)))) ++
    (bitOf (tr (bitv (beqL (tr j) (tr 2)))) ++ (bitOf (dp j (tr (x.length + 2))) ++
      bitOf (dp (dp j (tr (x.length + 1))).length x)))) = fp x j
  rw [beq_tr, beq_tr, beq_tr, bit_beq, bit_beq, bit_beq, dp_tr, dp_tr, bit_lt, tr_len, bit_nth]
  rfl

theorem gpin_val (m R K L1 j b : Nat) (q x : List Bool) (hb : b < K) :
    gpin m R K q (enc (tr L1) (enc x (enc (tr j) (tr b)))) =
      encCl (L1 + 1) [(pinB m R q (fp x j) b, (0, (j, b)))] := by
  have h1 : fE (enc (tr L1) (enc x (enc (tr j) (tr b)))) = tr L1 := fE_enc _ _
  have ej : Jf (enc (tr L1) (enc x (enc (tr j) (tr b)))) = tr j := by
    show fE (sE (sE (enc (tr L1) (enc x (enc (tr j) (tr b)))))) = tr j
    rw [sE_enc, sE_enc, fE_enc]
  have eb : Bf (enc (tr L1) (enc x (enc (tr j) (tr b)))) = tr b := by
    show sE (sE (sE (enc (tr L1) (enc x (enc (tr j) (tr b)))))) = tr b
    rw [sE_enc, sE_enc, sE_enc]
  have hp : (fp x j).length = 5 := rfl
  unfold gpin oneL TB5
  rw [pF_val, h1, ej, eb, tr_len j, tr_len b, tr_len L1, look_val (pinB m R q) 5 K (fp x j) hp b hb]
  show enc (enc [pinB m R q (fp x j) b] (enc (cmpl (tr (L1 + 1))) (enc (binB (L1 + 1) j) (tr b)))) [] ++ [] = _
  rw [zs_cmpl]
  rfl

theorem cf_gpin (m R K : Nat) (q : List Bool) : CompF (PinP K) (gpin m R K q) := by
  let P := PinP K
  have hE : forall w, P w -> IsE w := fun w h => match h with
    | Exists.intro L1 (Exists.intro x (Exists.intro j (Exists.intro b hw))) =>
      Exists.intro (tr L1) (Exists.intro _ hw.1)
  have hE2 : forall w, P w -> IsE (sE w) := fun w h => match h with
    | Exists.intro L1 (Exists.intro x (Exists.intro j (Exists.intro b hw))) => by
      rw [hw.1, sE_enc]; exact Exists.intro x (Exists.intro _ rfl)
  have hE3 : forall w, P w -> IsE (sE (sE w)) := fun w h => match h with
    | Exists.intro L1 (Exists.intro x (Exists.intro j (Exists.intro b hw))) => by
      rw [hw.1, sE_enc, sE_enc]; exact Exists.intro (tr j) (Exists.intro _ rfl)
  have cL : CompF P fE := cf_mono IsE P fE Found.Owf219.cf_fst hE
  have cS : CompF P sE := cf_mono IsE P sE Found.Owf219.cf_drop hE
  have cS2 : CompF P (fun w => sE (sE w)) := cf_comp P IsE sE sE cS Found.Owf219.cf_drop hE2
  have cX : CompF P Xf := cf_comp P IsE sE fE cS Found.Owf219.cf_fst hE2
  have cJ : CompF P Jf := cf_comp P IsE (fun w => sE (sE w)) fE cS2 Found.Owf219.cf_fst hE3
  have cB : CompF P Bf := cf_comp P IsE (fun w => sE (sE w)) sE cS2 Found.Owf219.cf_drop hE3
  have hJ : forall w, P w -> Jf w = tr (Jf w).length := fun w h => match h with
    | Exists.intro L1 (Exists.intro x (Exists.intro j (Exists.intro b hw))) => by
      have e : Jf w = tr j := by
        show fE (sE (sE w)) = tr j
        rw [hw.1, sE_enc, sE_enc, fE_enc]
      rw [e, tr_len]
  have hB : forall w, P w -> Bf w = tr (Bf w).length := fun w h => match h with
    | Exists.intro L1 (Exists.intro x (Exists.intro j (Exists.intro b hw))) => by
      have e : Bf w = tr b := by
        show sE (sE (sE w)) = tr b
        rw [hw.1, sE_enc, sE_enc, sE_enc]
      rw [e, tr_len]
  have hL0 : forall w, P w -> fE w = tr (fE w).length := fun w h => match h with
    | Exists.intro L1 (Exists.intro x (Exists.intro j (Exists.intro b hw))) => by
      rw [hw.1, fE_enc, tr_len]
  have cbit : forall h : List Bool -> List Bool, CompF P h -> CompF P (fun w => bitOf (h w)) := fun h c =>
    cf_tk2 P _ _ (cf_one P) (cf_app2 P _ _ c (cf_const P [false])) (fun _ => 1) (fun _ _ => rfl)
  have cXl : CompF P (fun w => tr (Xf w).length) :=
    cf_comp P (fun _ => True) Xf (fun y => tr y.length) cX (cf_len _) (fun _ _ => True.intro)
  have ceq : forall c : List Bool, CompF P (fun w => bitOf (tr (bitv (beqL (Jf w) c)))) := fun c =>
    cbit _ (Found.Owf310.cf_eq2 P Jf (fun _ => c) cJ (cf_const P c))
  have c3 : CompF P (fun w => dp (Jf w).length ([true, true] ++ tr (Xf w).length)) :=
    cf_dp2 P Jf _ cJ (cf_app2 P _ _ (cf_const P [true, true]) cXl) (fun w => (Jf w).length) hJ
  have c4a : CompF P (fun w => dp (Jf w).length ([true] ++ tr (Xf w).length)) :=
    cf_dp2 P Jf _ cJ (cf_app2 P _ _ (cf_const P [true]) cXl) (fun w => (Jf w).length) hJ
  have h4a : forall w, P w -> dp (Jf w).length ([true] ++ tr (Xf w).length) =
      tr (dp (Jf w).length ([true] ++ tr (Xf w).length)).length := fun w _ => by
    show dp (Jf w).length (tr ((Xf w).length + 1)) = tr (dp (Jf w).length (tr ((Xf w).length + 1))).length
    rw [dp_tr, tr_len]
  have c4 : CompF P (fun w => dp (dp (Jf w).length ([true] ++ tr (Xf w).length)).length (Xf w)) :=
    cf_dp2 P _ Xf c4a cX (fun w => (dp (Jf w).length ([true] ++ tr (Xf w).length)).length) h4a
  have cP : CompF P pF := cf_app2 P _ _ (ceq []) (cf_app2 P _ _ (ceq [true]) (cf_app2 P _ _ (ceq [true, true])
    (cf_app2 P _ _ (cbit _ c3) (cbit _ c4))))
  have hpl : forall w, P w -> (pF w).length = 5 := fun w h => match h with
    | Exists.intro L1 (Exists.intro x (Exists.intro j (Exists.intro b hw))) => by
      rw [hw.1, pF_val]; rfl
  have cBl : CompF P (fun w => tr (Bf w).length) := cf_ext P _ _ cB (fun w h => (hB w h).symm)
  have cLk := cf_look (pinB m R q) 5 K P pF (fun w => (Bf w).length) cP cBl hpl
  have cO : CompF P oneL := cf_app2 P _ _ (cf_const P [true]) cL
  have cL1 : CompF P (fun w => tr ((fE w).length + 1)) :=
    cf_ext P _ _ cO (fun w h => by
      show tr ((fE w).length + 1) = true :: fE w
      exact congrArg (List.cons true) (hL0 w h).symm)
  have cJl : CompF P (fun w => tr (Jf w).length) := cf_ext P _ _ cJ (fun w h => (hJ w h).symm)
  have hLe : forall w, P w -> (fE w).length + 1 <= w.length := fun w h => match h with
    | Exists.intro L1 (Exists.intro x (Exists.intro j (Exists.intro b hw))) => by
      rw [hw.1, fE_enc]; exact enc_fst_le _ _
  have cBin := cf_binU P (fun w => (fE w).length + 1) (fun w => (Jf w).length) cL1 cJl hLe
  exact cf_app2 P _ _ (cf_cons2 P _ _ (cf_cons2 P _ _ cLk (cf_cons2 P _ _ (cf_cmpl P oneL cO)
    (cf_cons2 P _ _ cBin cB))) (cf_const P [])) (cf_const P [])

end Found.Pnp305

#print axioms Found.Pnp305.tk0
#print axioms Found.Pnp305.bitOf_cons
#print axioms Found.Pnp305.bitOf_len
#print axioms Found.Pnp305.beq_tr
#print axioms Found.Pnp305.dp0
#print axioms Found.Pnp305.dp_tr
#print axioms Found.Pnp305.bit_lt
#print axioms Found.Pnp305.bit_nth
#print axioms Found.Pnp305.bit_beq
#print axioms Found.Pnp305.pF_val
#print axioms Found.Pnp305.gpin_val
#print axioms Found.Pnp305.cf_gpin
