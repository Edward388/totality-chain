/-
  T330 piece 2451. found/Pnp2451 -- the three verifiers of the Sigma_3 collapse (M8, collapse step 4).

  chk kk body X accepts the witness w = wR X of the input x = fET X when |w| = kk x, |w| <= |x| and body X; it is
  polynomial-time when kk and body are (cf_chk, by the selector form selc), and it accepts only witnesses of length
  kk x <= |x| (chk_len). For a polynomial-time phi (inputs enc y (enc a (enc b c))):
    V1 on enc (enc y (enc a b)) c checks phi (witness length |y|),
    V2 on enc (enc d (enc y a)) b checks that the code d evaluates to false on enc y (enc a b) (Pnp2447.evO),
    V3 on enc (enc d y) a checks that the code d evaluates to false on enc y a.
  v1_val, v2_val, v3_val give their values on well-formed inputs with witness length |y|.
    * selc, chk, cf_chk, chk_len, enc_ge, chk_val, nz, cf_nz, b1, b2, b3, V1, V2, V3, k1, k2, k3, cf_V1, cf_V2, cf_V3,
      v1_val, v2_val, v3_val.
  CIC dependence: none.
-/
import found.Pnp2450
import found.Pnp2447

namespace Found.Pnp2451

set_option autoImplicit false

open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf308 (lead)
open Found.Owf219 (CompF cf_comp cf_ext IsE)
open Found.Owf274 (cf_cons2)
open Found.Pnp271 (cf_const)
open Found.Pnp241 (selE sel_le sel_gt)
open Found.Pnp1010 (BF cf_sel)
open Found.Pnp267 (T)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp266 (wR wR_enc cf_wR)
open Found.Pnp2439 (cf_lenOf)
open Found.Pnp2445 (cf_leadOf)
open Found.Pnp2447 (evO cf_evO)

theorem selc (v : Bool) (a b : Nat) : selE [v] [false] a b = [Nat.ble a b && v] := by
  cases h : Nat.ble a b with
  | true => exact sel_le _ _ a b (Nat.le_of_ble_eq_true h)
  | false => exact sel_gt _ _ a b (Found.Pnp2436.ble_false a b h)

/-- Accept w = wR X for x = fET X when |w| = kk x, |w| <= |x| and body X. -/
def chk (kk : List Bool -> Nat) (body : List Bool -> Bool) (X : List Bool) : Bool :=
  Nat.ble (wR X).length (fET X).length && (Nat.ble (kk (fET X)) (wR X).length &&
    (Nat.ble (wR X).length (kk (fET X)) && body X))

theorem cf_chk (kk : List Bool -> Nat) (body : List Bool -> Bool) (ck : CompF T (fun x => tr (kk x)))
    (cb : BF T body) : BF T (chk kk body) := by
  have cK : CompF T (fun X => tr (kk (fET X))) := cf_comp T T fET _ cf_fET ck (fun _ _ => True.intro)
  have cW : CompF T (fun X => tr (wR X).length) := cf_lenOf T _ cf_wR
  have cX : CompF T (fun X => tr (fET X).length) := cf_lenOf T _ cf_fET
  have s1 := cf_sel T _ _ _ _ cb (cf_const T [false]) cW cK
  have s1' : CompF T (fun X => [Nat.ble (wR X).length (kk (fET X)) && body X]) :=
    cf_ext T _ _ s1 (fun X _ => (selc _ _ _).symm)
  have s2 := cf_sel T _ _ _ _ s1' (cf_const T [false]) cK cW
  have s2' : CompF T (fun X => [Nat.ble (kk (fET X)) (wR X).length &&
      (Nat.ble (wR X).length (kk (fET X)) && body X)]) := cf_ext T _ _ s2 (fun X _ => (selc _ _ _).symm)
  have s3 := cf_sel T _ _ _ _ s2' (cf_const T [false]) cW cX
  exact cf_ext T _ _ s3 (fun X _ => (selc _ _ _).symm)

theorem and_l {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => exact h

theorem and_r {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion h

theorem chk_len (kk : List Bool -> Nat) (body : List Bool -> Bool) (x w : List Bool)
    (h : chk kk body (enc x w) = true) : w.length = kk x /\ w.length <= x.length := by
  unfold chk at h
  rw [fET_enc, wR_enc] at h
  have h1 := Nat.le_of_ble_eq_true (and_l h)
  have h2 := Nat.le_of_ble_eq_true (and_l (and_r h))
  have h3 := Nat.le_of_ble_eq_true (and_l (and_r (and_r h)))
  exact ⟨Nat.le_antisymm h3 h2, h1⟩

theorem enc_ge (y r : List Bool) : y.length <= (enc y r).length := by
  rw [Found.Owf140.enc_len]
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

theorem chk_val (kk : List Bool -> Nat) (body : List Bool -> Bool) (x w : List Bool) (h1 : w.length <= x.length)
    (h2 : w.length = kk x) : chk kk body (enc x w) = body (enc x w) := by
  unfold chk
  rw [fET_enc, wR_enc, Nat.ble_eq_true_of_le h1, <- h2, Nat.ble_eq_true_of_le (Nat.le_refl _)]
  rfl

/-- The code evaluates to false: [true] when evO gives the empty list. -/
def nz (E : List Bool) : Bool := Nat.ble (lead E) 0 && true

theorem cf_nz (P : List Bool -> Prop) (E : List Bool -> List Bool) (cE : CompF P E) : CompF P (fun z => [nz (E z)]) :=
  cf_ext P _ _ (cf_sel P _ _ _ (fun _ => 0) (cf_const P [true]) (cf_const P [false]) (cf_leadOf _ cE) (cf_const P (tr 0)))
    (fun _ _ => (selc true _ _).symm)

section
variable (phi : List Bool -> Bool)

def b1 (X : List Bool) : Bool :=
  phi (enc (fET (fET X)) (enc (fET (wR (fET X))) (enc (wR (wR (fET X))) (wR X))))
def b2 (X : List Bool) : Bool :=
  nz (evO (enc (fET (fET X)) (enc (fET (wR (fET X))) (enc (wR (wR (fET X))) (wR X)))))
def b3 (X : List Bool) : Bool :=
  nz (evO (enc (fET (fET X)) (enc (wR (fET X)) (wR X))))

def k1 (x : List Bool) : Nat := (fET x).length
def k2 (x : List Bool) : Nat := (fET (wR x)).length
def k3 (x : List Bool) : Nat := (wR x).length

def V1 : List Bool -> Bool := chk k1 (b1 phi)
def V2 : List Bool -> Bool := chk k2 b2
def V3 : List Bool -> Bool := chk k3 b3

theorem cfW (A : List Bool -> List Bool) (cA : CompF T A) : CompF T (fun X => wR (A X)) :=
  cf_comp T T A wR cA cf_wR (fun _ _ => True.intro)
theorem cfF (A : List Bool -> List Bool) (cA : CompF T A) : CompF T (fun X => fET (A X)) :=
  cf_comp T T A fET cA cf_fET (fun _ _ => True.intro)

theorem cf_in4 : CompF T (fun X => enc (fET (fET X)) (enc (fET (wR (fET X))) (enc (wR (wR (fET X))) (wR X)))) :=
  cf_cons2 T _ _ (cfF _ cf_fET) (cf_cons2 T _ _ (cfF _ (cfW _ cf_fET)) (cf_cons2 T _ _ (cfW _ (cfW _ cf_fET)) cf_wR))

theorem cf_V1 (hphi : BF T phi) : BF T (V1 phi) :=
  cf_chk k1 (b1 phi) (cf_lenOf T _ cf_fET) (cf_comp T T _ (fun y => [phi y]) cf_in4 hphi (fun _ _ => True.intro))

theorem cf_V2 : BF T V2 :=
  cf_chk k2 b2 (cf_lenOf T _ (cfF _ cf_wR))
    (cf_nz T _ (cf_comp T IsE _ evO cf_in4 cf_evO (fun _ _ => ⟨_, _, rfl⟩)))

theorem cf_V3 : BF T V3 :=
  cf_chk k3 b3 (cf_lenOf T _ cf_wR)
    (cf_nz T _ (cf_comp T IsE _ evO (cf_cons2 T _ _ (cfF _ cf_fET) (cf_cons2 T _ _ (cfW _ cf_fET) cf_wR)) cf_evO
      (fun _ _ => ⟨_, _, rfl⟩)))

theorem v1_val (y a b c : List Bool) (h : c.length = y.length) :
    V1 phi (enc (enc y (enc a b)) c) = phi (enc y (enc a (enc b c))) := by
  unfold V1
  rw [chk_val k1 (b1 phi) _ c (h ▸ enc_ge y _) (by unfold k1; rw [fET_enc, h])]
  unfold b1
  rw [fET_enc, wR_enc, fET_enc, wR_enc, fET_enc, wR_enc]

theorem v2_val (d y a b : List Bool) (h : b.length = y.length) :
    V2 (enc (enc d (enc y a)) b) = nz (evO (enc d (enc y (enc a b)))) := by
  unfold V2
  rw [chk_val k2 b2 _ b (h ▸ Nat.le_trans (enc_ge y a) (Nat.le_trans (Nat.le_add_left _ _)
    (Nat.le_of_eq (Found.Owf140.enc_len d (enc y a)).symm))) (by unfold k2; rw [wR_enc, fET_enc, h])]
  unfold b2
  rw [fET_enc, wR_enc, fET_enc, wR_enc, fET_enc, wR_enc]

theorem v3_val (d y a : List Bool) (h : a.length = y.length) :
    V3 (enc (enc d y) a) = nz (evO (enc d (enc y a))) := by
  unfold V3
  rw [chk_val k3 b3 _ a (h ▸ Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq (Found.Owf140.enc_len d y).symm))
    (by unfold k3; rw [wR_enc, h])]
  unfold b3
  rw [fET_enc, wR_enc, fET_enc, wR_enc]

end

end Found.Pnp2451

#print axioms Found.Pnp2451.selc
#print axioms Found.Pnp2451.cf_chk
#print axioms Found.Pnp2451.and_l
#print axioms Found.Pnp2451.and_r
#print axioms Found.Pnp2451.chk_len
#print axioms Found.Pnp2451.enc_ge
#print axioms Found.Pnp2451.chk_val
#print axioms Found.Pnp2451.cf_nz
#print axioms Found.Pnp2451.cfW
#print axioms Found.Pnp2451.cfF
#print axioms Found.Pnp2451.cf_in4
#print axioms Found.Pnp2451.cf_V1
#print axioms Found.Pnp2451.cf_V2
#print axioms Found.Pnp2451.cf_V3
#print axioms Found.Pnp2451.v1_val
#print axioms Found.Pnp2451.v2_val
#print axioms Found.Pnp2451.v3_val
