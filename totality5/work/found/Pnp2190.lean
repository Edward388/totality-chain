/-
  T330 piece 2190. found/Pnp2190 -- the advice-bit codeword bit is computed (4th cell, hNo step H6: bitGb
  t N ta tm i0 i1 z i of totality4 lib/acc/AccChkLBb, with the tables read from the input).

  vC r j is the bit of block r at place j: the parity dot product of the bits of j (most significant first,
  rvO of binT) with the t+1 low bits of the Horner value at the field index r (Pnp2186). bitC walks over the
  N blocks of length B (Pnp2189): bitC = walk B vC 0 N i (bitC_walk). The pair reached by the walk and the
  two bound checks are computed, so [bitC] is computed on every input (cf_bitC).
    * vC, bitC, bitC_walk, sel2, bitC_sel, cE_mono, i0_le, cf_bitC.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2189
import lib.Semi

namespace Found.Pnp2190

set_option autoImplicit false

open Found.Pnp3 (PE pe)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_ext cf_id cf_mono)
open Found.Pnp2181 (sEkT fldT cf_fldT cf_sEkT fldT_enc0 fldT_encS sEkT_encS)
open Found.Pnp241 (selE sel_le sel_gt)
open Found.Pnp2184 (rvO revT revT_val cf_revT)
open Found.Pnp2186 (hE rfE evE evE_rf cf_evE cE)
open Found.Pnp2187 (binT cf_binT)
open Found.Pnp2188 (dotB cf_dotB)
open Found.Pnp2189 (walk wv itW walk_itW gW iterW cf_itW itW_le)

theorem len_binT : forall (t v : Nat), (binT t v).length = t
  | 0, _ => rfl
  | t + 1, v => congrArg (fun k => k + 1) (len_binT t (Found.Pnp2187.dv 2 v))

def vC (uA uM : List Bool) (t N i0 i1 : Nat) (w : List Bool) (r j : Nat) : Bool :=
  dotB (rvO (binT (t + 1) j) []) (binT (t + 1) (evE (cE uA uM N r i0 i1) (tr i0) w).length)

def bitC (uA uM : List Bool) (t N i0 i1 : Nat) (w : List Bool) (B i : Nat) : Bool :=
  wv B (vC uA uM t N i0 i1 w) N (itW B N (0, i))

theorem bitC_walk (uA uM : List Bool) (t N i0 i1 : Nat) (w : List Bool) (B i : Nat) :
    bitC uA uM t N i0 i1 w B i = walk B (vC uA uM t N i0 i1 w) 0 N i := by
  rw [walk_itW, Nat.zero_add]
  rfl

/-- The two bound checks of wv as two selections. -/
def sel2 (X : List Bool) (s i N B : Nat) : List Bool := selE (selE X [false] (s + 1) N) [false] (i + 1) B

theorem bitC_sel (uA uM : List Bool) (t N i0 i1 : Nat) (w : List Bool) (B i : Nat) :
    [bitC uA uM t N i0 i1 w B i] = sel2 [vC uA uM t N i0 i1 w (itW B N (0, i)).1 (itW B N (0, i)).2]
      (itW B N (0, i)).1 (itW B N (0, i)).2 N B := by
  unfold bitC sel2
  cases Nat.decLt (itW B N (0, i)).2 B with
  | isTrue h2 =>
    rw [sel_le _ _ _ _ h2]
    cases Nat.decLt (itW B N (0, i)).1 N with
    | isTrue h1 =>
      rw [sel_le _ _ _ _ h1, Found.Pnp2189.wv_lt _ _ _ _ h2 h1]
    | isFalse h1 =>
      rw [sel_gt _ _ _ _ (Nat.lt_succ_of_le (Nat.le_of_not_lt h1)), Found.Pnp2189.wv_nlim _ _ _ _ h1]
  | isFalse h2 =>
    rw [sel_gt _ _ _ _ (Nat.lt_succ_of_le (Nat.le_of_not_lt h2))]
    unfold wv
    cases Nat.decLt (itW B N (0, i)).2 B with
    | isTrue h' => exact absurd h' h2
    | isFalse _ => rfl

theorem cE_mono (uA uM : List Bool) (N x i0 i1 : Nat) (hx : x <= N) :
    (cE uA uM N x i0 i1).length <= (cE uA uM N N i0 i1).length := by
  unfold cE
  rw [Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf140.enc_len,
    Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf140.enc_len,
    Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf140.enc_len,
    Found.Owf147.tr_len, Found.Owf147.tr_len]
  refine Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left ?_ _) _) _
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hx hx) 2) _

theorem i0_le (uA uM : List Bool) (N x i0 i1 : Nat) : (tr i0).length <= (cE uA uM N x i0 i1).length := by
  unfold cE
  rw [Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf140.enc_len,
    Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf147.tr_len]
  refine Nat.le_trans ?_ (Nat.le_add_left _ _)
  refine Nat.le_trans ?_ (Nat.le_add_left _ _)
  refine Nat.le_trans ?_ (Nat.le_add_left _ _)
  refine Nat.le_trans ?_ (Nat.le_add_left _ _)
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_right i0 i0) (Nat.le_add_right _ 2)) (Nat.le_add_right _ _)

theorem cf_bitC (R : List Bool -> Prop) (uA uM w : List Bool -> List Bool) (t N i0 i1 B i : List Bool -> Nat)
    (cA : CompF R uA) (cM : CompF R uM) (cw : CompF R w) (ct : CompF R (fun z => tr (t z)))
    (cN : CompF R (fun z => tr (N z))) (c0 : CompF R (fun z => tr (i0 z))) (c1 : CompF R (fun z => tr (i1 z)))
    (cB : CompF R (fun z => tr (B z))) (ci : CompF R (fun z => tr (i z))) (P : PE)
    (hW : forall z, R z -> N z + i z + B z <= pe P z.length)
    (hE : forall z, R z -> (w z).length + (cE (uA z) (uM z) (N z) (N z) (i0 z) (i1 z)).length <= pe P z.length)
    (ht : forall z, R z -> t z + 1 <= z.length) :
    CompF R (fun z => [bitC (uA z) (uM z) (t z) (N z) (i0 z) (i1 z) (w z) (B z) (i z)]) := by
  have cS := cf_itW R N i B cN ci cB P hW
  let st : List Bool -> List Bool := fun z => iterL gW (N z) (enc (tr 0) (enc (tr (i z)) (tr (B z))))
  have vst : forall z, st z = enc (tr (itW (B z) (N z) (0, i z)).1) (enc (tr (itW (B z) (N z) (0, i z)).2) (tr (B z))) :=
    fun z => iterW (B z) (N z) 0 (i z)
  have cs : CompF R (fun z => tr (itW (B z) (N z) (0, i z)).1) :=
    cf_ext R _ _ (cf_comp R (fun _ => True) st (fldT 0) cS (cf_fldT 0) (fun _ _ => True.intro))
      (fun z _ => by show _ = fldT 0 (st z); rw [vst, fldT_enc0])
  have cj : CompF R (fun z => tr (itW (B z) (N z) (0, i z)).2) :=
    cf_ext R _ _ (cf_comp R (fun _ => True) st (fldT 1) cS (cf_fldT 1) (fun _ _ => True.intro))
      (fun z _ => by show _ = fldT 1 (st z); rw [vst, fldT_encS, fldT_enc0])
  have hsN : forall z, (itW (B z) (N z) (0, i z)).1 <= N z := fun z => by
    have h := (itW_le (B z) (N z) 0 (i z)).1
    rw [Nat.zero_add] at h
    exact h
  have cC : CompF R (fun z => cE (uA z) (uM z) (N z) (itW (B z) (N z) (0, i z)).1 (i0 z) (i1 z)) :=
    Found.Owf274.cf_cons2 _ _ _ cA (Found.Owf274.cf_cons2 _ _ _ cM (Found.Owf274.cf_cons2 _ _ _ cN
      (Found.Owf274.cf_cons2 _ _ _ cs (Found.Owf274.cf_cons2 _ _ _ c0
        (Found.Owf274.cf_cons2 _ _ _ c1 (Found.Owf222.cf_nil R))))))
  have cEv := cf_evE R (fun z => cE (uA z) (uM z) (N z) (itW (B z) (N z) (0, i z)).1 (i0 z) (i1 z))
    (fun z => tr (i0 z)) w cC c0 cw P (fun z _ => i0_le _ _ _ _ _ _)
    (fun z hz => Nat.le_trans (Nat.add_le_add_left (cE_mono _ _ _ _ _ _ (hsN z)) _) (hE z hz))
  have cT1 : CompF R (fun z => tr (t z + 1)) := Found.Pnp267.cf_add R t (fun _ => 1) ct (Found.Owf274.cf_one R)
  have cBv : CompF R (fun z => binT (t z + 1)
      (evE (cE (uA z) (uM z) (N z) (itW (B z) (N z) (0, i z)).1 (i0 z) (i1 z)) (tr (i0 z)) (w z)).length) :=
    cf_binT R (fun z => t z + 1) _ cT1 (Found.Pnp1023.cf_lenOf R _ cEv) ht
  have cBj : CompF R (fun z => binT (t z + 1) (itW (B z) (N z) (0, i z)).2) := cf_binT R (fun z => t z + 1) _ cT1 cj ht
  have cRj : CompF R (fun z => revT (binT (t z + 1) (itW (B z) (N z) (0, i z)).2)) :=
    cf_comp R (fun _ => True) _ revT cBj cf_revT (fun _ _ => True.intro)
  have cD := cf_dotB R _ _ cRj cBv (.mul (.c 2) .x) (fun z hz => by
    rw [revT_val, Found.Pnp2184.len_rvO, len_binT, len_binT]
    show t z + 1 + 0 + (t z + 1) <= 2 * z.length
    have e : t z + 1 + 0 + (t z + 1) = 2 * (t z + 1) := by lib_nat
    rw [e]
    exact Nat.mul_le_mul_left 2 (ht z hz))
  have cV : CompF R (fun z => [vC (uA z) (uM z) (t z) (N z) (i0 z) (i1 z) (w z) (itW (B z) (N z) (0, i z)).1
      (itW (B z) (N z) (0, i z)).2]) :=
    cf_ext R _ _ cD (fun z _ => by unfold vC; rw [revT_val])
  have cF : CompF R (fun _ => [false]) :=
    cf_ext R _ _ (cf_comp R (fun _ => True) _ Found.Owf308.inc (Found.Owf274.cf_one R) (Found.Owf308.cf_inc _)
      (fun _ _ => True.intro)) (fun _ _ => rfl)
  have cs1 : CompF R (fun z => tr ((itW (B z) (N z) (0, i z)).1 + 1)) :=
    Found.Pnp267.cf_add R _ (fun _ => 1) cs (Found.Owf274.cf_one R)
  have cj1 : CompF R (fun z => tr ((itW (B z) (N z) (0, i z)).2 + 1)) :=
    Found.Pnp267.cf_add R _ (fun _ => 1) cj (Found.Owf274.cf_one R)
  have cIn := Found.Owf283.cf_selS R _ _ (fun z => (itW (B z) (N z) (0, i z)).1 + 1) N cV cF cs1 cN
  have cIn' : CompF R (fun z => selE [vC (uA z) (uM z) (t z) (N z) (i0 z) (i1 z) (w z) (itW (B z) (N z) (0, i z)).1
      (itW (B z) (N z) (0, i z)).2] [false] ((itW (B z) (N z) (0, i z)).1 + 1) (N z)) := cIn
  have cOut := Found.Owf283.cf_selS R _ _ (fun z => (itW (B z) (N z) (0, i z)).2 + 1) B cIn' cF cj1 cB
  exact cf_ext R _ _ cOut (fun z _ => by rw [bitC_sel]; rfl)

end Found.Pnp2190

#print axioms Found.Pnp2190.len_binT
#print axioms Found.Pnp2190.vC
#print axioms Found.Pnp2190.bitC
#print axioms Found.Pnp2190.bitC_walk
#print axioms Found.Pnp2190.sel2
#print axioms Found.Pnp2190.bitC_sel
#print axioms Found.Pnp2190.cE_mono
#print axioms Found.Pnp2190.i0_le
#print axioms Found.Pnp2190.cf_bitC
