/-
  T330 piece 279. found/Pnp279 -- the diagonal bit with a computed clock and a computed simulated
  input (route W, step W4b).

  Pnp258 runs the lenient interpreter on x itself for pe A |x| steps. Here the clock K w and the
  simulated input X w are any maps computed on all strings: finG runs the program coded in X w on
  X w for K w steps, and dgG w is [1] unless that run has ended with register 16 beginning with 1.
  With K w = lead w and X w = dp 1 (dp (lead w) w) on w = 1^(2^|x|) 0 x this is the diagonal with
  clock 2^|x| on x (Pnp280).
    * finG, sumG, dgG, fin_shapeG, fin_slG, fin_rrG, rl_st0G, cf_finG, cf_hbG, cf_r1G, cf_sumG, cf_dgG.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp278

namespace Found.Pnp279

open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Owf222 (cf_nil)
open Found.Owf274 (cf_one cf_cons2 cf_app2)
open Found.Owf275 (cf_tk2)
open Found.Owf283 (cf_selS)
open Found.Owf308 (lead cf_lead)
open Found.Pnp241 (selE)
open Found.Pnp243 (encR RR readF cf_read)
open Found.Pnp246 (rE)
open Found.Pnp252 (rs0 len_rs0)
open Found.Pnp253 (trk len17)
open Found.Pnp255 (SL codeL cf_codeL sl_vals)
open Found.Pnp256 (zS)
open Found.Pnp257 (RL runL runL_val cf_runL iter_shape)
open Found.Pnp258 (cE mD st0 st0_val len_c cf_st0 tr_add)

section
variable (K : List Bool -> Nat) (X : List Bool -> List Bool)

def finG (w : List Bool) : List Bool := runL (enc (tr (K w)) (st0 (X w)))
def sumG (w : List Bool) : Nat :=
  lead (tk 2 (codeL (finG K X w))) + lead (tk 1 (readF (enc (tr 16) (rE (finG K X w)))))
def dgG (w : List Bool) : List Bool := selE (tr 1) [] (sumG K X w) 2

theorem fin_shapeG (w : List Bool) :
    Exists fun pc' : Nat => Exists fun rs' : List (List Bool) =>
      finG K X w = zS pc' (cE (X w)) rs' /\ rs'.length = (rs0 (X w) (mD (X w))).length := by
  have ⟨pc', rs', h1, _, h3, _⟩ := iter_shape (cE (X w)) (K w) (0 + (cE (X w)).length) 0 (rs0 (X w) (mD (X w)))
    (Nat.zero_le _) (Nat.le_add_left _ _) (len_c (X w))
  refine Exists.intro pc' (Exists.intro rs' (And.intro ?_ h3))
  show runL (enc (tr (K w)) (st0 (X w))) = _
  rw [runL_val, st0_val]
  exact h1

theorem fin_slG (w : List Bool) : SL (finG K X w) := by
  have ⟨pc', rs', h1, h2⟩ := fin_shapeG K X w
  rw [h1]
  refine Exists.intro pc' (Exists.intro (cE (X w)) (Exists.intro rs' (And.intro ?_ rfl)))
  rw [h2]; exact len_c (X w)

theorem fin_rrG (w : List Bool) : RR (enc (tr 16) (rE (finG K X w))) := by
  have ⟨pc', rs', h1, h2⟩ := fin_shapeG K X w
  rw [h1]
  have e : rE (zS pc' (cE (X w)) rs') = encR rs' := (sl_vals pc' (cE (X w)) rs').2.2
  rw [e]
  refine Exists.intro 16 (Exists.intro rs' (And.intro ?_ rfl))
  rw [h2, len_rs0]
  show 16 < 13 + ((cE (X w)).length + 3 + 1)
  rw [len17]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self 16) (Nat.le_add_left 17 _)

theorem rl_st0G (k : Nat) (x : List Bool) : RL (enc (tr k) (st0 x)) := by
  rw [st0_val]
  exact Exists.intro k (Exists.intro 0 (Exists.intro (cE x) (Exists.intro (rs0 x (mD x))
    (And.intro (len_c x) rfl))))

variable (cK : CompF (fun _ => True) (fun w => tr (K w))) (cX : CompF (fun _ => True) X)

include cK cX in
theorem cf_finG : CompF (fun _ => True) (finG K X) :=
  cf_comp (fun _ => True) RL (fun w => enc (tr (K w)) (st0 (X w))) runL
    (cf_cons2 (fun _ => True) (fun w => tr (K w)) (fun w => st0 (X w)) cK
      (cf_comp _ (fun _ => True) X st0 cX cf_st0 (fun _ _ => True.intro))) cf_runL
    (fun w _ => rl_st0G (K w) (X w))

include cK cX in
theorem cf_sumG : CompF (fun _ => True) (fun w => tr (sumG K X w)) := by
  have cF := cf_finG K X cK cX
  have cCode : CompF (fun _ => True) (fun w => codeL (finG K X w)) :=
    cf_comp _ SL (finG K X) codeL cF cf_codeL (fun w _ => fin_slG K X w)
  have cH : CompF (fun _ => True) (fun w => tk 2 (codeL (finG K X w))) :=
    cf_tk2 _ (fun _ => tr 2) _ (trk _ 2) cCode (fun _ => 2) (fun _ _ => rfl)
  have cRE : CompF (fun _ => True) (fun w => rE (finG K X w)) :=
    cf_comp _ SL (finG K X) rE cF Found.Pnp255.cf_rL (fun w _ => fin_slG K X w)
  have cRd : CompF (fun _ => True) (fun w => readF (enc (tr 16) (rE (finG K X w)))) :=
    cf_comp _ RR (fun w => enc (tr 16) (rE (finG K X w))) readF (cf_cons2 _ _ _ (trk _ 16) cRE) cf_read
      (fun w _ => fin_rrG K X w)
  have cR : CompF (fun _ => True) (fun w => tk 1 (readF (enc (tr 16) (rE (finG K X w))))) :=
    cf_tk2 _ (fun _ => tr 1) _ (cf_one _) cRd (fun _ => 1) (fun _ _ => rfl)
  have c1 := cf_comp _ (fun _ => True) _ (fun y => tr (lead y)) cH (cf_lead _) (fun _ _ => True.intro)
  have c2 := cf_comp _ (fun _ => True) _ (fun y => tr (lead y)) cR (cf_lead _) (fun _ _ => True.intro)
  exact cf_ext (fun _ => True) _ (fun w => tr (sumG K X w)) (cf_app2 _ _ _ c1 c2)
    (fun w _ => (tr_add _ _).symm)

include cK cX in
theorem cf_dgG : CompF (fun _ => True) (dgG K X) :=
  cf_selS _ (fun _ => tr 1) (fun _ => []) (sumG K X) (fun _ => 2) (cf_one _) (cf_nil _) (cf_sumG K X cK cX) (trk _ 2)

end

end Found.Pnp279

#print axioms Found.Pnp279.fin_shapeG
#print axioms Found.Pnp279.fin_slG
#print axioms Found.Pnp279.fin_rrG
#print axioms Found.Pnp279.rl_st0G
#print axioms Found.Pnp279.cf_finG
#print axioms Found.Pnp279.cf_sumG
#print axioms Found.Pnp279.cf_dgG
