/-
  T330 piece 2517. found/Pnp2517 -- the circuit verifiers of the Sigma_3 collapse for P/poly (chain 6-7, CollapseP
  step 1).
  Avoids: CollapseP (Pnp2507) is the P/poly form of the collapse of Pnp2452; the formula evaluator evO of Pnp2447 is
  replaced by the circuit value cvpZ of Pnp968, which is already polynomial-time on every string (cf_cvp).
  On inputs enc (enc d (enc y a)) b (resp. enc (enc d y) a) the verifiers W2, W3 accept a witness of length |y| when
  the circuit description d (encD C o of Pnp760) evaluates to false on enc y (enc a b) (resp. enc y a):
  w2_val, w3_val. Both are polynomial-time (cf_W2, cf_W3) with the checker chk of Pnp2451.
    * c2, c3, W2, W3, cf_in3, cf_in2, cf_W2, cf_W3, w2_val, w3_val.
  CIC dependence: none.
-/
import found.Pnp2451
import found.Pnp968

namespace Found.Pnp2517

set_option autoImplicit false

open Found.Pnp4 (enc)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Owf274 (cf_cons2)
open Found.Pnp1010 (BF bf_not)
open Found.Pnp267 (T)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp266 (wR wR_enc cf_wR)
open Found.Pnp2439 (cf_lenOf)
open Found.Pnp968 (cvpZ cf_cvp)
open Found.Pnp2451 (chk cf_chk chk_val enc_ge k2 k3 cfW cfF)

/-- The circuit d is false on enc y (enc a b), for X = enc (enc d (enc y a)) b. -/
def c2 (X : List Bool) : Bool :=
  !cvpZ (enc (enc (fET (wR (fET X))) (enc (wR (wR (fET X))) (wR X))) (fET (fET X)))
/-- The circuit d is false on enc y a, for X = enc (enc d y) a. -/
def c3 (X : List Bool) : Bool :=
  !cvpZ (enc (enc (wR (fET X)) (wR X)) (fET (fET X)))

def W2 : List Bool -> Bool := chk k2 c2
def W3 : List Bool -> Bool := chk k3 c3

theorem cf_in3 : CompF T (fun X => enc (enc (fET (wR (fET X))) (enc (wR (wR (fET X))) (wR X))) (fET (fET X))) :=
  cf_cons2 T _ _ (cf_cons2 T _ _ (cfF _ (cfW _ cf_fET)) (cf_cons2 T _ _ (cfW _ (cfW _ cf_fET)) cf_wR)) (cfF _ cf_fET)

theorem cf_in2 : CompF T (fun X => enc (enc (wR (fET X)) (wR X)) (fET (fET X))) :=
  cf_cons2 T _ _ (cf_cons2 T _ _ (cfW _ cf_fET) cf_wR) (cfF _ cf_fET)

theorem cf_W2 : BF T W2 :=
  cf_chk k2 c2 (cf_lenOf T _ (cfF _ cf_wR))
    (bf_not T _ (cf_comp T (fun _ => True) _ (fun z => [cvpZ z]) cf_in3 cf_cvp (fun _ _ => True.intro)))

theorem cf_W3 : BF T W3 :=
  cf_chk k3 c3 (cf_lenOf T _ cf_wR)
    (bf_not T _ (cf_comp T (fun _ => True) _ (fun z => [cvpZ z]) cf_in2 cf_cvp (fun _ _ => True.intro)))

theorem w2_val (d y a b : List Bool) (h : b.length = y.length) :
    W2 (enc (enc d (enc y a)) b) = !cvpZ (enc (enc y (enc a b)) d) := by
  unfold W2
  rw [chk_val k2 c2 _ b (h ▸ Nat.le_trans (enc_ge y a) (Nat.le_trans (Nat.le_add_left _ _)
    (Nat.le_of_eq (Found.Owf140.enc_len d (enc y a)).symm))) (by unfold k2; rw [wR_enc, fET_enc, h])]
  unfold c2
  rw [fET_enc, wR_enc, fET_enc, wR_enc, fET_enc, wR_enc]

theorem w3_val (d y a : List Bool) (h : a.length = y.length) :
    W3 (enc (enc d y) a) = !cvpZ (enc (enc y a) d) := by
  unfold W3
  rw [chk_val k3 c3 _ a (h ▸ Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq (Found.Owf140.enc_len d y).symm))
    (by unfold k3; rw [wR_enc, h])]
  unfold c3
  rw [fET_enc, wR_enc, fET_enc, wR_enc]

end Found.Pnp2517

#print axioms Found.Pnp2517.cf_in3
#print axioms Found.Pnp2517.cf_in2
#print axioms Found.Pnp2517.cf_W2
#print axioms Found.Pnp2517.cf_W3
#print axioms Found.Pnp2517.w2_val
#print axioms Found.Pnp2517.w3_val
