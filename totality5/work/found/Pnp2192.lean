/-
  T330 piece 2192. found/Pnp2192 -- the agreement count of the advice-bit checker is computed (4th cell,
  hNo step H8: agrH (bitGt ... z) (bitAt tg) 0 |tg| in chkLBt of totality4 lib/acc/AccLEncT).

  eqb, eqbB, bitAt, agrH are copies of the definitions in totality4 lib/acc. The place context is
  ctxT uA uM w tg t N i0 i1 B tl; the bit hA at place j compares the codeword bit bitC (Pnp2190) with
  bit j of the table tg. It reads its fields from the input with one extra bit appended, so the width
  bound of the bit list holds on every string (fET_lt). hA is computed on every string (cf_hA), returns
  one bit, and its leading bit is eqb (bitC ... j) (bitAt tg j) (hA_val); the sum over the places is agrH
  (sum_agrH), so the agreement count is computed (cf_agr).
    * eqb, eqbB, bitAt, agrH, ctxT, ctx_snoc, enc_app, eqb_dot, bit_tk, fET_lt, bnd13, rdC, yB, yT, hA, cf_hA,
      hA_len, hA_val, sum_agrH, cf_agr.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2191
import lib.Semi

namespace Found.Pnp2192

set_option autoImplicit false

open Found.Pnp3 (PE pe)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc dbl)
open Found.Owf37 (tk dp)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_ext cf_id cf_mono unE)
open Found.Owf308 (lead)
open Found.Pnp261 (fET fET_val)
open Found.Pnp2181 (sEkT fldT cf_fldT cf_sEkT fldT_enc0 fldT_encS sEkT_encS)
open Found.Pnp2186 (cE len_fldT len_unE1)
open Found.Pnp2188 (dotB cf_dotB)
open Found.Pnp2190 (bitC cf_bitC)
open Found.Pnp2191 (sumB cf_sumB)

def eqb (a b : Bool) : Nat := match a, b with
  | false, false => 1
  | false, true => 0
  | true, false => 0
  | true, true => 1

def eqbB (x y : Bool) : Bool := match x, y with
  | false, false => true
  | false, true => false
  | true, false => false
  | true, true => true

def bitAt : List Bool -> Nat -> Bool
  | [], _ => false
  | x :: _, 0 => x
  | _ :: xs, k + 1 => bitAt xs k

def agrH (f g : Nat -> Bool) : Nat -> Nat -> Nat
  | _, 0 => 0
  | s, N + 1 => eqb (f s) (g s) + agrH f g (s + 1) N

def ctxT (uA uM w tg : List Bool) (t N i0 i1 B : Nat) (tl : List Bool) : List Bool :=
  enc uA (enc uM (enc w (enc tg (enc (tr t) (enc (tr N) (enc (tr i0) (enc (tr i1) (enc (tr B) tl))))))))

theorem enc_app (a w x : List Bool) : enc a w ++ x = enc a (w ++ x) := by
  unfold enc
  rw [Found.Owf140.app_assoc']
  rfl

theorem ctx_snoc (uA uM w tg : List Bool) (t N i0 i1 B : Nat) (x : List Bool) :
    ctxT uA uM w tg t N i0 i1 B [] ++ x = ctxT uA uM w tg t N i0 i1 B x := by
  unfold ctxT
  rw [enc_app, enc_app, enc_app, enc_app, enc_app, enc_app, enc_app, enc_app, enc_app]
  rfl

theorem eqb_dot (a b : Bool) : [eqbB a b] = [dotB [true, dotB [a, b] [true, true]] [true, true]] := by
  cases a <;> cases b <;> rfl

theorem bit_tk : forall (l : List Bool) (j : Nat), tk 1 (dp j l ++ [false]) = [bitAt l j]
  | [], 0 => rfl
  | [], j + 1 => rfl
  | x :: xs, 0 => by
    show tk 1 (dp 0 (x :: xs) ++ [false]) = [x]
    rw [Found.Pnp240.dp0]
    show x :: tk 0 (xs ++ [false]) = [x]
    rw [Found.Pnp241.tk0]
  | x :: xs, j + 1 => bit_tk xs j

theorem unE_lt : forall (z : List Bool), Not (z = []) -> (unE z).1.length + 1 <= z.length
  | [], h => absurd rfl h
  | [_], _ => Nat.le_refl _
  | true :: _ :: _, _ => Nat.succ_le_succ (Nat.zero_le _)
  | false :: _ :: r, _ => Nat.succ_le_succ (Nat.succ_le_succ (Nat.le_trans (len_unE1 r) (Nat.le_refl _)))

theorem fET_lt (z : List Bool) (L : Nat) (hz : z.length <= L) (hL : 1 <= L) : (fET z).length + 1 <= L := by
  cases z with
  | nil => exact hL
  | cons b r =>
    rw [fET_val]
    exact Nat.le_trans (unE_lt (b :: r) (fun h => nomatch h)) hz

theorem bnd13 (a b c d e g w L : Nat) (ha : a <= L) (hb : b <= L) (hc : c <= L) (hd : d <= L) (he : e <= L)
    (hg : g <= L) (hw : w <= L) :
    w + (a + a + 2 + (b + b + 2 + (c + c + 2 + (d + d + 2 + (e + e + 2 + (g + g + 2 + 0)))))) <= 13 * L + 12 := by
  have s := Nat.add_le_add hw (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add ha ha) 2)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hb hb) 2)
      (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hc hc) 2)
        (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hd hd) 2)
          (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add he he) 2)
            (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hg hg) 2) 0))))))
  refine Nat.le_trans s (Nat.le_of_eq ?_)
  lib_nat

/-- The codeword bit read from a place string y (with the extra bit already appended). -/
def yB (y : List Bool) : Bool :=
  bitC (fldT 1 y) (fldT 2 y) (fldT 5 y).length (fldT 6 y).length (fldT 7 y).length (fldT 8 y).length (fldT 3 y)
    (fldT 9 y).length (fldT 0 y).length

/-- The table bit read from a place string y. -/
def yT (y : List Bool) : Bool := bitAt (fldT 4 y) (fldT 0 y).length

def core (y : List Bool) : List Bool := [eqbB (yB y) (yT y)]

def hA (y : List Bool) : List Bool := core (y ++ [true])

theorem cf_core : CompF (fun y => 1 <= y.length) core := by
  let R : List Bool -> Prop := fun y => 1 <= y.length
  have cfl : forall k, CompF R (fun y => fldT k y) := fun k => cf_mono _ _ _ (cf_fldT k) (fun _ _ => True.intro)
  have cnl : forall k, CompF R (fun y => tr (fldT k y).length) := fun k => Found.Pnp1023.cf_lenOf R _ (cfl k)
  have lk : forall k (y : List Bool), (fldT k y).length <= y.length := fun k y => len_fldT k _
  have cBit := cf_bitC R (fun y => fldT 1 y) (fun y => fldT 2 y)
    (fun y => fldT 3 y) (fun y => (fldT 5 y).length) (fun y => (fldT 6 y).length)
    (fun y => (fldT 7 y).length) (fun y => (fldT 8 y).length)
    (fun y => (fldT 9 y).length) (fun y => (fldT 0 y).length)
    (cfl 1) (cfl 2) (cfl 3) (cnl 5) (cnl 6) (cnl 7) (cnl 8) (cnl 9) (cnl 0)
    (.add (.mul (.c 13) .x) (.c 12))
    (fun y _ => by
      show (fldT 6 y).length + (fldT 0 y).length + (fldT 9 y).length <= 13 * y.length + 12
      have s := Nat.add_le_add (Nat.add_le_add (lk 6 y) (lk 0 y)) (lk 9 y)
      refine Nat.le_trans s ?_
      have e : y.length + y.length + y.length + (10 * y.length + 12) = 13 * y.length + 12 := by lib_nat
      rw [<- e]
      exact Nat.le_add_right _ _)
    (fun y _ => by
      show _ <= 13 * y.length + 12
      unfold cE
      rw [Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf140.enc_len,
        Found.Owf140.enc_len, Found.Owf140.enc_len]
      repeat rw [Found.Owf147.tr_len]
      exact bnd13 _ _ _ _ _ _ _ _ (lk 1 y) (lk 2 y) (lk 6 y) (lk 6 y) (lk 7 y) (lk 8 y) (lk 3 y))
    (fun y hy => fET_lt _ _ (Found.Pnp2182.len_sEkT 5 _) hy)
  have cBit' : CompF R (fun y => [yB y]) := cBit
  have cDp : CompF R (fun y => dp (fldT 0 y).length (fldT 4 y)) :=
    Found.Owf275.cf_dp2 R _ _ (cnl 0) (cfl 4) (fun y => (fldT 0 y).length) (fun _ _ => rfl)
  have cF : CompF R (fun _ => [false]) :=
    cf_ext R _ _ (cf_comp R (fun _ => True) _ Found.Owf308.inc (Found.Owf274.cf_one R) (Found.Owf308.cf_inc _)
      (fun _ _ => True.intro)) (fun _ _ => rfl)
  have cTb : CompF R (fun y => tk 1 (dp (fldT 0 y).length (fldT 4 y) ++ [false])) :=
    Found.Owf275.cf_tk2 R (fun _ => tr 1) _ (Found.Owf274.cf_one R) (Found.Owf274.cf_app2 R _ _ cDp cF)
      (fun _ => 1) (fun _ _ => rfl)
  have cT : CompF R (fun y => [yT y]) := cf_ext R _ _ cTb (fun y _ => by unfold yT; rw [bit_tk])
  have c2 : CompF R (fun _ => tr 2) := Found.Pnp2183.cf_trC R 2
  have cAB : CompF R (fun y => [yB y] ++ [yT y]) := Found.Owf274.cf_app2 R _ _ cBit' cT
  have cX := cf_dotB R _ (fun _ => tr 2) cAB c2 (.c 4) (fun _ _ => Nat.le_refl 4)
  have cTX : CompF R (fun y => [true] ++ [dotB ([yB y] ++ [yT y]) (tr 2)]) :=
    Found.Owf274.cf_app2 R _ _ (Found.Owf274.cf_one R) cX
  have cO := cf_dotB R _ (fun _ => tr 2) cTX c2 (.c 4) (fun _ _ => Nat.le_refl 4)
  exact cf_ext R _ _ cO (fun y _ => by unfold core; rw [eqb_dot]; rfl)

theorem cf_hA : CompF (fun _ => True) hA :=
  cf_comp (fun _ => True) (fun y => 1 <= y.length) (fun y => y ++ [true]) core
    (Found.Owf274.cf_app2 _ _ _ (cf_id _) (Found.Owf274.cf_one _)) cf_core
    (fun y _ => by rw [Found.Pnp238.len_app']; exact Nat.le_add_left 1 _)

theorem hA_len (y : List Bool) : (hA y).length <= 1 := Nat.le_refl 1

theorem rdC (j : Nat) (uA uM w tg : List Bool) (t N i0 i1 B : Nat) (x : List Bool) :
    let y := enc (tr j) (ctxT uA uM w tg t N i0 i1 B x)
    fldT 0 y = tr j /\ fldT 1 y = uA /\ fldT 2 y = uM /\ fldT 3 y = w /\ fldT 4 y = tg /\ fldT 5 y = tr t /\
      fldT 6 y = tr N /\ fldT 7 y = tr i0 /\ fldT 8 y = tr i1 /\ fldT 9 y = tr B := by
  unfold ctxT
  refine And.intro (fldT_enc0 _ _) (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))))
  · rw [fldT_encS, fldT_enc0]
  · rw [fldT_encS, fldT_encS, fldT_enc0]
  · rw [fldT_encS, fldT_encS, fldT_encS, fldT_enc0]
  · rw [fldT_encS, fldT_encS, fldT_encS, fldT_encS, fldT_enc0]
  · rw [fldT_encS, fldT_encS, fldT_encS, fldT_encS, fldT_encS, fldT_enc0]
  · rw [fldT_encS, fldT_encS, fldT_encS, fldT_encS, fldT_encS, fldT_encS, fldT_enc0]
  · rw [fldT_encS, fldT_encS, fldT_encS, fldT_encS, fldT_encS, fldT_encS, fldT_encS, fldT_enc0]
  · rw [fldT_encS, fldT_encS, fldT_encS, fldT_encS, fldT_encS, fldT_encS, fldT_encS, fldT_encS, fldT_enc0]
  · rw [fldT_encS, fldT_encS, fldT_encS, fldT_encS, fldT_encS, fldT_encS, fldT_encS, fldT_encS, fldT_encS, fldT_enc0]

theorem lead_eq (a b : Bool) : lead [eqbB a b] = eqb a b := by
  cases a <;> cases b <;> rfl

theorem hA_val (j : Nat) (uA uM w tg : List Bool) (t N i0 i1 B : Nat) :
    lead (hA (enc (tr j) (ctxT uA uM w tg t N i0 i1 B []))) = eqb (bitC uA uM t N i0 i1 w B j) (bitAt tg j) := by
  unfold hA core
  rw [enc_app, ctx_snoc]
  have ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := rdC j uA uM w tg t N i0 i1 B [true]
  unfold yB yT
  rw [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, Found.Owf147.tr_len, Found.Owf147.tr_len, Found.Owf147.tr_len,
    Found.Owf147.tr_len, Found.Owf147.tr_len, Found.Owf147.tr_len]
  exact lead_eq _ _

theorem sum_agrH (h : List Bool -> List Bool) (ctx : List Bool) (f g : Nat -> Bool)
    (hv : forall j, lead (h (enc (tr j) ctx)) = eqb (f j) (g j)) : forall (L s : Nat), sumB h ctx s L = agrH f g s L
  | 0, _ => rfl
  | L + 1, s => by
    show lead (h (enc (tr s) ctx)) + sumB h ctx (s + 1) L = eqb (f s) (g s) + agrH f g (s + 1) L
    rw [hv s, sum_agrH h ctx f g hv L (s + 1)]

theorem cf_agr (R : List Bool -> Prop) (uA uM w tg : List Bool -> List Bool) (t N i0 i1 B : List Bool -> Nat)
    (cA : CompF R uA) (cM : CompF R uM) (cw : CompF R w) (cg : CompF R tg) (ct : CompF R (fun z => tr (t z)))
    (cN : CompF R (fun z => tr (N z))) (c0 : CompF R (fun z => tr (i0 z))) (c1 : CompF R (fun z => tr (i1 z)))
    (cB : CompF R (fun z => tr (B z))) (P : PE)
    (hb : forall z, R z -> (tg z).length + (ctxT (uA z) (uM z) (w z) (tg z) (t z) (N z) (i0 z) (i1 z) (B z) []).length
      <= pe P z.length) :
    CompF R (fun z => tr (agrH (fun j => bitC (uA z) (uM z) (t z) (N z) (i0 z) (i1 z) (w z) (B z) j) (bitAt (tg z))
      0 (tg z).length)) := by
  have cC : CompF R (fun z => ctxT (uA z) (uM z) (w z) (tg z) (t z) (N z) (i0 z) (i1 z) (B z) []) :=
    Found.Owf274.cf_cons2 _ _ _ cA (Found.Owf274.cf_cons2 _ _ _ cM (Found.Owf274.cf_cons2 _ _ _ cw
      (Found.Owf274.cf_cons2 _ _ _ cg (Found.Owf274.cf_cons2 _ _ _ ct (Found.Owf274.cf_cons2 _ _ _ cN
        (Found.Owf274.cf_cons2 _ _ _ c0 (Found.Owf274.cf_cons2 _ _ _ c1
          (Found.Owf274.cf_cons2 _ _ _ cB (Found.Owf222.cf_nil R)))))))))
  have cS := cf_sumB R hA cf_hA hA_len _ (fun z => (tg z).length) cC (Found.Pnp1023.cf_lenOf R tg cg) P hb
  exact cf_ext R _ _ cS (fun z _ => by
    rw [sum_agrH hA _ _ _ (fun j => hA_val j _ _ _ _ _ _ _ _ _)])

end Found.Pnp2192

#print axioms Found.Pnp2192.eqb
#print axioms Found.Pnp2192.eqbB
#print axioms Found.Pnp2192.bitAt
#print axioms Found.Pnp2192.agrH
#print axioms Found.Pnp2192.ctxT
#print axioms Found.Pnp2192.enc_app
#print axioms Found.Pnp2192.ctx_snoc
#print axioms Found.Pnp2192.eqb_dot
#print axioms Found.Pnp2192.bit_tk
#print axioms Found.Pnp2192.unE_lt
#print axioms Found.Pnp2192.fET_lt
#print axioms Found.Pnp2192.bnd13
#print axioms Found.Pnp2192.yB
#print axioms Found.Pnp2192.yT
#print axioms Found.Pnp2192.core
#print axioms Found.Pnp2192.hA
#print axioms Found.Pnp2192.cf_core
#print axioms Found.Pnp2192.cf_hA
#print axioms Found.Pnp2192.hA_len
#print axioms Found.Pnp2192.rdC
#print axioms Found.Pnp2192.lead_eq
#print axioms Found.Pnp2192.hA_val
#print axioms Found.Pnp2192.sum_agrH
#print axioms Found.Pnp2192.cf_agr
