/-
  T330 piece 2197. found/Pnp2197 -- the advice-bit language is in NP (4th cell, hNo step H9: the language
  L5 u = anyS (c5 u) (allBits (wl5 u)) of the bit of a witness that passes the advice-bit check).

  For an input u (fields as in Pnp2196) and a witness w: agr5 is the agreement count of the codeword bits
  with the table tg (Pnp2192), chk5 is K <= agr5 together with the advice check agC (Pnp2193), and c5 adds
  the witness bit at place valM jb. The witness length wl5 u is 2^|jb| when 2^|jb| <= |u| and 0 otherwise
  (Pnp2194). The verifier V5 reads u and w from enc u w and returns [|w| = wl5 u && chk5 u w && bit], the
  bit read at the place cut at |w| (Pnp2195, bit_cap). V5 is computed on every input (cf_V5), its first bit
  is c5 u w on witnesses of length wl5 u (v5_yes) and is true only on them (v5_no), so L5 is in NP_RM
  (l5_np, by Pnp2180.np_search).
    * agr5, chk5, c5, wl5, vOut, V5, and_dot, ble_sel, beq_sel, wl5_le, bnd19, len_parts, cf_V5, v5_val, v5_yes,
      v5_no, L5, l5_np.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2196
import lib.Semi

namespace Found.Pnp2197

set_option autoImplicit false

open Found.Pnp3 (PE pe)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp)
open Found.Owf219 (CompF cf_comp cf_ext cf_id cf_mono)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp2181 (sEkT fldT sET sET_enc cf_sET)
open Found.Pnp241 (selE sel_le sel_gt)
open Found.Pnp2188 (dotB cf_dotB)
open Found.Pnp2190 (bitC)
open Found.Pnp2192 (agrH bitAt ctxT cf_agr bit_tk)
open Found.Pnp2193 (agC cf_agC cxG beq_self beq_lt)
open Found.Pnp2194 (wlC cf_wlC wl_le wl_gt capN)
open Found.Pnp2195 (valM hC hC_zero bit_cap cf_hC)
open Found.Pnp2196

def agr5 (u w : List Bool) : Nat :=
  agrH (fun j => bitC (uAo u) (uMo u) (fT u) (fN u) (fi0 u) (fi1 u) w (fB u) j) (bitAt (ftg u)) 0 (ftg u).length

def chk5 (u w : List Bool) : Bool := Nat.ble (fK u) (agr5 u w) && agC (faR u) (fbs u) w (fnA u)

def c5 (u w : List Bool) : Bool := chk5 u w && bitAt w (valM (fjb u))

def wl5 (u : List Bool) : Nat := wlC u.length (fjb u).length

def vOut (u w : List Bool) : List Bool :=
  [Nat.beq w.length (wl5 u) && (chk5 u w && bitAt w (hC w.length 0 (fjb u)))]

def V5 (x : List Bool) : List Bool := vOut (fET x) (sET x)

theorem and_dot (a b : Bool) : [a && b] = [dotB [a] [b]] := by cases a <;> cases b <;> rfl

theorem ble_sel (k a : Nat) : [Nat.ble k a] = selE [true] [false] k a := by
  cases Nat.decLe k a with
  | isTrue h => rw [sel_le _ _ _ _ h, Nat.ble_eq_true_of_le h]
  | isFalse h =>
    rw [sel_gt _ _ _ _ (Nat.lt_of_not_le h)]
    cases hh : Nat.ble k a with
    | true => exact absurd (Nat.le_of_ble_eq_true hh) h
    | false => rfl

theorem beq_sel (a b : Nat) : [Nat.beq a b] = selE (selE [true] [false] a b) [false] b a := by
  cases Nat.decLe b a with
  | isTrue h1 =>
    rw [sel_le _ _ _ _ h1]
    cases Nat.decLe a b with
    | isTrue h2 =>
      rw [sel_le _ _ _ _ h2, Nat.le_antisymm h2 h1, beq_self]
    | isFalse h2 =>
      rw [sel_gt _ _ _ _ (Nat.lt_of_not_le h2)]
      cases hh : Nat.beq a b with
      | true => exact absurd (Nat.le_of_eq (Nat.eq_of_beq_eq_true hh)) h2
      | false => rfl
  | isFalse h1 =>
    rw [sel_gt _ _ _ _ (Nat.lt_of_not_le h1)]
    cases hh : Nat.beq a b with
    | true => exact absurd (Nat.le_of_eq (Nat.eq_of_beq_eq_true hh).symm) h1
    | false => rfl

theorem wl5_le (u : List Bool) : wl5 u <= u.length := by
  unfold wl5
  cases Nat.decLe (2 ^ (fjb u).length) u.length with
  | isTrue h => rw [wl_le _ _ h]; exact h
  | isFalse h => rw [wl_gt _ _ (Nat.lt_of_not_le h)]; exact Nat.zero_le _

theorem bnd19 (a b c d e f g h i x L : Nat) (ha : a <= L) (hb : b <= L) (hc : c <= L) (hd : d <= L) (he : e <= L)
    (hf : f <= L) (hg : g <= L) (hh : h <= L) (hi : i <= L) (hx : x <= L) :
    x + (a + a + 2 + (b + b + 2 + (c + c + 2 + (d + d + 2 + (e + e + 2 + (f + f + 2 + (g + g + 2 + (h + h + 2 +
      (i + i + 2 + 0))))))))) <= 19 * L + 18 := by
  have p : forall y : Nat, y <= L -> y + y + 2 <= L + L + 2 := fun y hy => Nat.add_le_add_right (Nat.add_le_add hy hy) 2
  have s := Nat.add_le_add hx (Nat.add_le_add (p a ha) (Nat.add_le_add (p b hb) (Nat.add_le_add (p c hc)
    (Nat.add_le_add (p d hd) (Nat.add_le_add (p e he) (Nat.add_le_add (p f hf) (Nat.add_le_add (p g hg)
      (Nat.add_le_add (p h hh) (Nat.add_le_add_right (p i hi) 0)))))))))
  refine Nat.le_trans s (Nat.le_of_eq ?_)
  lib_nat

theorem lfe (k : Nat) (u : List Bool) : (fET (sEkT k u)).length <= u.length :=
  Nat.le_trans (Found.Pnp2186.len_fET _) (Found.Pnp2182.len_sEkT k u)

theorem lse (k : Nat) (u : List Bool) : (sEkT k u).length <= u.length := Found.Pnp2182.len_sEkT k u

def kA (x : List Bool) : List Bool := [Nat.ble (fK (fET x)) (agr5 (fET x) (sET x))]
def aC (x : List Bool) : List Bool := [agC (faR (fET x)) (fbs (fET x)) (sET x) (fnA (fET x))]
def wB (x : List Bool) : List Bool := [bitAt (sET x) (hC (sET x).length 0 (fjb (fET x)))]
def lQ (x : List Bool) : List Bool := [Nat.beq (sET x).length (wl5 (fET x))]

theorem v5_form (x : List Bool) : V5 x = [dotB (lQ x) [dotB [dotB (kA x) (aC x)] (wB x)]] := by
  unfold V5 vOut chk5 kA aC wB lQ
  rw [and_dot, and_dot, and_dot]

theorem l_faR (u : List Bool) : (faR u).length <= u.length := lse _ _
theorem l_fbs (u : List Bool) : (fbs u).length <= u.length := lfe _ _
theorem l_fnA (u : List Bool) : fnA u <= u.length := lfe _ _
theorem l_uAo (u : List Bool) : (uAo u).length <= u.length := lse _ _
theorem l_uMo (u : List Bool) : (uMo u).length <= u.length := lse _ _
theorem l_ftg (u : List Bool) : (ftg u).length <= u.length := lfe _ _
theorem l_fT (u : List Bool) : fT u <= u.length := lfe _ _
theorem l_fN (u : List Bool) : fN u <= u.length := lfe _ _
theorem l_fB (u : List Bool) : fB u <= u.length := lfe _ _
theorem l_fi0 (u : List Bool) : fi0 u <= u.length := lfe _ _
theorem l_fi1 (u : List Bool) : fi1 u <= u.length := lfe _ _
theorem l_fjb (u : List Bool) : (fjb u).length <= u.length := lse _ _

theorem cf_V5 : CompF (fun _ => True) V5 := by
  let R : List Bool -> Prop := fun _ => True
  have cu : CompF R fET := cf_fET
  have cw : CompF R sET := cf_sET
  have hu : forall x, R x -> (fET x).length <= pe .x x.length := fun x _ => Found.Pnp2186.len_fET x
  have hw : forall x, (sET x).length <= x.length := fun x => Found.Pnp2182.len_sET x
  have cT := cf_fT R fET cu .x hu
  have cN := cf_fN R fET cu .x hu
  have cB := cf_fB R fET cu .x hu
  have cA := cf_uAo R fET cu .x hu
  have cM := cf_uMo R fET cu .x hu
  have c0 := cf_fi0 R fET cu .x hu
  have c1 := cf_fi1 R fET cu .x hu
  have cg := cf_ftg R fET cu .x hu
  have cK := cf_fK R fET cu .x hu
  have cn := cf_fnA R fET cu .x hu
  have caR := cf_faR R fET cu .x hu
  have cbs := cf_fbs R fET cu .x hu
  have cjb := cf_fjb R fET cu .x hu
  -- the agreement count
  have cAg := cf_agr R (fun x => uAo (fET x)) (fun x => uMo (fET x)) sET (fun x => ftg (fET x)) (fun x => fT (fET x))
    (fun x => fN (fET x)) (fun x => fi0 (fET x)) (fun x => fi1 (fET x)) (fun x => fB (fET x)) cA cM cw cg cT cN c0 c1 cB
    (.add (.mul (.c 19) .x) (.c 18)) (fun x _ => by
      show _ <= 19 * x.length + 18
      unfold ctxT
      repeat rw [Found.Owf140.enc_len]
      repeat rw [Found.Owf147.tr_len]
      have L : (fET x).length <= x.length := Found.Pnp2186.len_fET x
      exact bnd19 _ _ _ _ _ _ _ _ _ _ _ (Nat.le_trans (l_uAo _) L) (Nat.le_trans (l_uMo _) L) (hw x)
        (Nat.le_trans (l_ftg _) L) (Nat.le_trans (l_fT _) L) (Nat.le_trans (l_fN _) L) (Nat.le_trans (l_fi0 _) L)
        (Nat.le_trans (l_fi1 _) L) (Nat.le_trans (l_fB _) L) (Nat.le_trans (l_ftg _) L))
  have cAg' : CompF R (fun x => tr (agr5 (fET x) (sET x))) := cAg
  have cKa : CompF R kA :=
    cf_ext R _ _ (Found.Owf283.cf_selS R _ _ (fun x => fK (fET x)) (fun x => agr5 (fET x) (sET x))
      (Found.Owf274.cf_one R) (cf_ext R _ _ (cf_comp R (fun _ => True) _ Found.Owf308.inc (Found.Owf274.cf_one R)
        (Found.Owf308.cf_inc _) (fun _ _ => True.intro)) (fun _ _ => rfl)) cK cAg')
      (fun x _ => ble_sel _ _)
  -- the advice check
  have cAC := cf_agC R (fun x => faR (fET x)) (fun x => fbs (fET x)) sET (fun x => fnA (fET x)) caR cbs cw cn
    (.add (.mul (.c 7) .x) (.c 6)) (fun x _ => by
      show _ <= 7 * x.length + 6
      unfold cxG
      repeat rw [Found.Owf140.enc_len]
      have L : (fET x).length <= x.length := Found.Pnp2186.len_fET x
      have h1 := Nat.le_trans (l_fnA _) L
      have h2 := Nat.le_trans (l_faR _) L
      have h3 := Nat.le_trans (l_fbs _) L
      have h4 := hw x
      have s := Nat.add_le_add h1 (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add h2 h2) 2)
        (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add h3 h3) 2)
          (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add h4 h4) 2) 0)))
      refine Nat.le_trans s (Nat.le_of_eq ?_)
      show x.length + (x.length + x.length + 2 + (x.length + x.length + 2 + (x.length + x.length + 2 + 0))) = 7 * x.length + 6
      lib_nat)
  -- the witness bit
  have cwl : CompF R (fun x => tr (sET x).length) := Found.Pnp1023.cf_lenOf R sET cw
  have cI := cf_hC R (fun x => (sET x).length) (fun x => fjb (fET x)) cwl cjb (.mul (.c 2) .x) (fun x _ => by
    show _ <= 2 * x.length
    have e : 2 * x.length = x.length + x.length := by lib_nat
    rw [e]
    exact Nat.add_le_add (hw x) (Nat.le_trans (l_fjb _) (Found.Pnp2186.len_fET x)))
  have cF : CompF R (fun _ => [false]) :=
    cf_ext R _ _ (cf_comp R (fun _ => True) _ Found.Owf308.inc (Found.Owf274.cf_one R) (Found.Owf308.cf_inc _)
      (fun _ _ => True.intro)) (fun _ _ => rfl)
  have cD : CompF R (fun x => dp (hC (sET x).length 0 (fjb (fET x))) (sET x)) :=
    Found.Owf275.cf_dp2 R _ _ cI cw (fun x => hC (sET x).length 0 (fjb (fET x))) (fun _ _ => rfl)
  have cWb : CompF R wB :=
    cf_ext R _ _ (Found.Owf275.cf_tk2 R (fun _ => tr 1) _ (Found.Owf274.cf_one R) (Found.Owf274.cf_app2 R _ _ cD cF)
      (fun _ => 1) (fun _ _ => rfl)) (fun x _ => (bit_tk _ _).symm)
  -- the length check
  have cU : CompF R (fun x => tr (fET x).length) := Found.Pnp1023.cf_lenOf R fET cu
  have cJ : CompF R (fun x => tr (fjb (fET x)).length) := Found.Pnp1023.cf_lenOf R _ cjb
  have cWL := cf_wlC R (fun x => (fET x).length) (fun x => (fjb (fET x)).length) cU cJ (.add .x (.c 1))
    (fun x _ => Nat.add_le_add_right (Found.Pnp2186.len_fET x) 1)
  have cWL' : CompF R (fun x => tr (wl5 (fET x))) := cWL
  have cIn := Found.Owf283.cf_selS R _ _ (fun x => (sET x).length) (fun x => wl5 (fET x)) (Found.Owf274.cf_one R) cF cwl cWL'
  have cIn' : CompF R (fun x => selE [true] [false] (sET x).length (wl5 (fET x))) := cIn
  have cLe := Found.Owf283.cf_selS R _ _ (fun x => wl5 (fET x)) (fun x => (sET x).length) cIn' cF cWL' cwl
  have cLen : CompF R lQ := cf_ext R _ _ cLe (fun x _ => beq_sel _ _)
  -- combine
  have cAC' : CompF R aC := cAC
  have d1 : CompF R (fun x => [dotB (kA x) (aC x)]) := cf_dotB R kA aC cKa cAC' (.c 2) (fun _ _ => Nat.le_refl 2)
  have d2 : CompF R (fun x => [dotB [dotB (kA x) (aC x)] (wB x)]) :=
    cf_dotB R _ wB d1 cWb (.c 2) (fun _ _ => Nat.le_refl 2)
  have d3 : CompF R (fun x => [dotB (lQ x) [dotB [dotB (kA x) (aC x)] (wB x)]]) :=
    cf_dotB R lQ _ cLen d2 (.c 2) (fun _ _ => Nat.le_refl 2)
  exact cf_ext R _ _ d3 (fun x _ => v5_form x)

theorem v5_val (u w : List Bool) :
    Found.Owf4.outBit (V5 (enc u w)) = (Nat.beq w.length (wl5 u) && c5 u w) := by
  unfold V5 vOut c5
  rw [fET_enc, sET_enc, hC_zero, bit_cap]
  show (Nat.beq w.length (wl5 u) && (chk5 u w && bitAt w (valM (fjb u)))) = _
  rfl

theorem tand (b : Bool) : (true && b) = b := rfl

theorem v5_yes (u w : List Bool) (h : w.length = wl5 u) : Found.Owf4.outBit (V5 (enc u w)) = c5 u w := by
  rw [v5_val, h, beq_self, tand]

theorem v5_no (u w : List Bool) (h : Found.Owf4.outBit (V5 (enc u w)) = true) : w.length = wl5 u := by
  rw [v5_val] at h
  cases hb : Nat.beq w.length (wl5 u) with
  | true => exact Nat.eq_of_beq_eq_true hb
  | false =>
    rw [hb] at h
    exact Bool.noConfusion h

/-- The advice-bit language. -/
def L5 (u : List Bool) : Bool := Found.Pnp2180.anyS (c5 u) (Found.Pnp8.allBits (wl5 u))

theorem l5_np : Found.Owf4.InNPrm L5 :=
  Found.Pnp2180.np_search c5 wl5 .x (fun u => wl5_le u) V5 (Found.Owf307.comp_of_cf V5 cf_V5) v5_yes v5_no

end Found.Pnp2197

#print axioms Found.Pnp2197.agr5
#print axioms Found.Pnp2197.chk5
#print axioms Found.Pnp2197.c5
#print axioms Found.Pnp2197.wl5
#print axioms Found.Pnp2197.vOut
#print axioms Found.Pnp2197.V5
#print axioms Found.Pnp2197.and_dot
#print axioms Found.Pnp2197.ble_sel
#print axioms Found.Pnp2197.beq_sel
#print axioms Found.Pnp2197.wl5_le
#print axioms Found.Pnp2197.bnd19
#print axioms Found.Pnp2197.lfe
#print axioms Found.Pnp2197.lse
#print axioms Found.Pnp2197.kA
#print axioms Found.Pnp2197.aC
#print axioms Found.Pnp2197.wB
#print axioms Found.Pnp2197.lQ
#print axioms Found.Pnp2197.v5_form
#print axioms Found.Pnp2197.l_faR
#print axioms Found.Pnp2197.l_fbs
#print axioms Found.Pnp2197.l_fnA
#print axioms Found.Pnp2197.l_uAo
#print axioms Found.Pnp2197.l_uMo
#print axioms Found.Pnp2197.l_ftg
#print axioms Found.Pnp2197.l_fT
#print axioms Found.Pnp2197.l_fN
#print axioms Found.Pnp2197.l_fB
#print axioms Found.Pnp2197.l_fi0
#print axioms Found.Pnp2197.l_fi1
#print axioms Found.Pnp2197.l_fjb
#print axioms Found.Pnp2197.cf_V5
#print axioms Found.Pnp2197.v5_val
#print axioms Found.Pnp2197.tand
#print axioms Found.Pnp2197.v5_yes
#print axioms Found.Pnp2197.v5_no
#print axioms Found.Pnp2197.L5
#print axioms Found.Pnp2197.l5_np
