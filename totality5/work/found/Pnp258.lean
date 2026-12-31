/-
  T330 piece 258. found/Pnp258 -- the diagonal bit, computed on every input (route W, W3 step
  U4 (e)).

  An input x is read as a code c (the k = lead x bits after the leading 1^k 0) and the whole of
  x as the input of the program coded by c. From the initial state with x in register 13 and
  |c| + 3 further empty registers (Pnp252), the lenient interpreter (Pnp257) runs pe A |x|
  steps. The diagonal list dgF x is [1] unless the final code begins with 1 1 (the counter is
  at the end) and register 16 begins with 1, in which case it is []. Its first bit is the
  diagonal language. dgF is computed on all strings (domain True).
    * tr_add, cf_trpe, cE, st0, finD, sumN, dgF;
    * st0_val, fin_sl, cf_finD, cf_dgF.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp257
import found.Pnp253

namespace Found.Pnp258

open Found.Pnp3 (PE pe)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp)
open Found.Owf147 (tr_len)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_ext cf_id)
open Found.Owf220 (IsU cf_poly)
open Found.Owf222 (cf_nil cf_len)
open Found.Owf274 (cf_one cf_cons2 cf_app2)
open Found.Owf275 (cf_tk2 cf_dp2)
open Found.Owf283 (cf_selS)
open Found.Owf308 (lead cf_lead)
open Found.Pnp241 (selE)
open Found.Pnp243 (encR RR readF cf_read)
open Found.Pnp246 (rE)
open Found.Pnp252 (rs0 twoT encR_rs0 len_rs0)
open Found.Pnp253 (trk tr_snoc tr_app3 twoT_eq len17)
open Found.Pnp255 (SL codeL cf_codeL sl_vals)
open Found.Pnp256 (zS)
open Found.Pnp257 (RL runL runL_val cf_runL iter_shape)

theorem tr_add (a : Nat) : forall b : Nat, tr a ++ tr b = tr (a + b)
  | 0 => Found.Owf125.app_nil' (tr a)
  | b + 1 => by
    show tr a ++ true :: tr b = true :: tr (a + b)
    rw [tr_snoc, tr_add a b]

theorem cf_trpe (Q : List Bool -> Prop) (A : PE) : CompF Q (fun z => tr (pe A z.length)) := by
  have c := cf_comp Q IsU (fun z => tr z.length) (fun y => tr (pe A y.length)) (cf_len Q) (cf_poly A)
    (fun z _ => Exists.intro _ rfl)
  exact cf_ext Q _ _ c (fun z _ => by rw [tr_len])

section
variable (A : PE)

def cE (x : List Bool) : List Bool := tk (lead x) (dp 1 (dp (lead x) x))
def mD (x : List Bool) : Nat := (cE x).length + 3
def st0 (x : List Bool) : List Bool :=
  enc (tr 0) (enc (cE x) (tr 26 ++ enc x ((tr (cE x).length ++ tr 3) ++ (tr (cE x).length ++ tr 3))))
def finD (x : List Bool) : List Bool := runL (enc (tr (pe A x.length)) (st0 x))
def sumN (x : List Bool) : Nat :=
  lead (tk 2 (codeL (finD A x))) + lead (tk 1 (readF (enc (tr 16) (rE (finD A x)))))
def dgF (x : List Bool) : List Bool := selE (tr 1) [] (sumN A x) 2

theorem st0_val (x : List Bool) : st0 x = zS 0 (cE x) (rs0 x (mD x)) := by
  show enc (tr 0) (enc (cE x) (tr 26 ++ enc x ((tr (cE x).length ++ tr 3) ++ (tr (cE x).length ++ tr 3)))) =
    enc (tr 0) (enc (cE x) (encR (rs0 x (mD x))))
  rw [encR_rs0, tr_app3, twoT_eq]
  rfl

theorem len_c (x : List Bool) : (cE x).length < (rs0 x (mD x)).length := by
  rw [len_rs0]
  show (cE x).length < 13 + ((cE x).length + 3 + 1)
  rw [len17]
  exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le 16)) _

theorem fin_shape (x : List Bool) :
    Exists fun pc' : Nat => Exists fun rs' : List (List Bool) =>
      finD A x = zS pc' (cE x) rs' /\ rs'.length = (rs0 x (mD x)).length := by
  have ⟨pc', rs', h1, _, h3, _⟩ := iter_shape (cE x) (pe A x.length) (0 + (cE x).length) 0 (rs0 x (mD x))
    (Nat.zero_le _) (Nat.le_add_left _ _) (len_c x)
  refine Exists.intro pc' (Exists.intro rs' (And.intro ?_ h3))
  show runL (enc (tr (pe A x.length)) (st0 x)) = _
  rw [runL_val, st0_val]
  exact h1

theorem fin_sl (x : List Bool) : SL (finD A x) := by
  have ⟨pc', rs', h1, h2⟩ := fin_shape A x
  rw [h1]
  refine Exists.intro pc' (Exists.intro (cE x) (Exists.intro rs' (And.intro ?_ rfl)))
  rw [h2]; exact len_c x

theorem fin_rr (x : List Bool) : RR (enc (tr 16) (rE (finD A x))) := by
  have ⟨pc', rs', h1, h2⟩ := fin_shape A x
  rw [h1]
  have e : rE (zS pc' (cE x) rs') = encR rs' := (sl_vals pc' (cE x) rs').2.2
  rw [e]
  refine Exists.intro 16 (Exists.intro rs' (And.intro ?_ rfl))
  rw [h2, len_rs0]
  show 16 < 13 + ((cE x).length + 3 + 1)
  rw [len17]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self 16) (Nat.le_add_left 17 _)

theorem cf_cE : CompF (fun _ => True) cE := by
  have cK : CompF (fun _ => True) (fun x => tr (lead x)) := cf_lead _
  have d1 : CompF (fun _ => True) (fun x => dp (lead x) x) :=
    cf_dp2 _ (fun x => tr (lead x)) (fun x => x) cK (cf_id _) lead (fun _ _ => rfl)
  have d2 : CompF (fun _ => True) (fun x => dp 1 (dp (lead x) x)) :=
    cf_dp2 _ (fun _ => tr 1) _ (cf_one _) d1 (fun _ => 1) (fun _ _ => rfl)
  exact cf_tk2 _ (fun x => tr (lead x)) _ cK d2 lead (fun _ _ => rfl)

theorem cf_st0 : CompF (fun _ => True) st0 := by
  have cC := cf_cE
  have cL : CompF (fun _ => True) (fun x => tr (cE x).length ++ tr 3) :=
    cf_app2 _ _ _ (cf_comp _ (fun _ => True) cE (fun y => tr y.length) cC (cf_len _) (fun _ _ => True.intro)) (trk _ 3)
  have cB := cf_app2 _ _ _ cL cL
  have cR := cf_app2 _ _ _ (trk (fun _ => True) 26) (cf_cons2 _ (fun x => x) _ (cf_id _) cB)
  exact cf_cons2 _ _ _ (trk _ 0) (cf_cons2 _ cE _ cC cR)

theorem rl_st0 (x : List Bool) : RL (enc (tr (pe A x.length)) (st0 x)) := by
  rw [st0_val]
  exact Exists.intro (pe A x.length) (Exists.intro 0 (Exists.intro (cE x) (Exists.intro (rs0 x (mD x))
    (And.intro (len_c x) rfl))))

theorem cf_finD : CompF (fun _ => True) (finD A) :=
  cf_comp (fun _ => True) RL (fun x => enc (tr (pe A x.length)) (st0 x)) runL
    (cf_cons2 (fun _ => True) (fun x => tr (pe A x.length)) st0 (cf_trpe _ A) cf_st0) cf_runL
    (fun x _ => rl_st0 A x)

def hbF (x : List Bool) : List Bool := tk 2 (codeL (finD A x))
def r1F (x : List Bool) : List Bool := tk 1 (readF (enc (tr 16) (rE (finD A x))))

theorem cf_hb : CompF (fun _ => True) (hbF A) := by
  have cCode : CompF (fun _ => True) (fun x => codeL (finD A x)) :=
    cf_comp _ SL (finD A) codeL (cf_finD A) cf_codeL (fun x _ => fin_sl A x)
  exact cf_tk2 _ (fun _ => tr 2) _ (trk _ 2) cCode (fun _ => 2) (fun _ _ => rfl)

theorem cf_r1 : CompF (fun _ => True) (r1F A) := by
  have cRE : CompF (fun _ => True) (fun x => rE (finD A x)) :=
    cf_comp _ SL (finD A) rE (cf_finD A) Found.Pnp255.cf_rL (fun x _ => fin_sl A x)
  have cRd : CompF (fun _ => True) (fun x => readF (enc (tr 16) (rE (finD A x)))) :=
    cf_comp _ RR (fun x => enc (tr 16) (rE (finD A x))) readF (cf_cons2 _ _ _ (trk _ 16) cRE) cf_read
      (fun x _ => fin_rr A x)
  exact cf_tk2 _ (fun _ => tr 1) _ (cf_one _) cRd (fun _ => 1) (fun _ _ => rfl)

theorem sum_eq (x : List Bool) : sumN A x = lead (hbF A x) + lead (r1F A x) := rfl

theorem cf_sum : CompF (fun _ => True) (fun x => tr (sumN A x)) := by
  have c1 : CompF (fun _ => True) (fun x => tr (lead (hbF A x))) :=
    cf_comp _ (fun _ => True) (hbF A) (fun y => tr (lead y)) (cf_hb A) (cf_lead _) (fun _ _ => True.intro)
  have c2 : CompF (fun _ => True) (fun x => tr (lead (r1F A x))) :=
    cf_comp _ (fun _ => True) (r1F A) (fun y => tr (lead y)) (cf_r1 A) (cf_lead _) (fun _ _ => True.intro)
  exact cf_ext (fun _ => True) (fun x => tr (lead (hbF A x)) ++ tr (lead (r1F A x))) (fun x => tr (sumN A x))
    (cf_app2 _ _ _ c1 c2) (fun x _ => by rw [sum_eq]; exact (tr_add _ _).symm)

theorem cf_dgF : CompF (fun _ => True) (dgF A) := by
  have h : CompF (fun _ => True) (fun x => selE (tr 1) [] (sumN A x) 2) :=
    cf_selS _ (fun _ => tr 1) (fun _ => []) (sumN A) (fun _ => 2) (cf_one _) (cf_nil _) (cf_sum A) (trk _ 2)
  exact h

end

end Found.Pnp258

#print axioms Found.Pnp258.tr_add
#print axioms Found.Pnp258.cf_trpe
#print axioms Found.Pnp258.st0_val
#print axioms Found.Pnp258.len_c
#print axioms Found.Pnp258.fin_shape
#print axioms Found.Pnp258.fin_sl
#print axioms Found.Pnp258.fin_rr
#print axioms Found.Pnp258.cf_cE
#print axioms Found.Pnp258.cf_st0
#print axioms Found.Pnp258.rl_st0
#print axioms Found.Pnp258.cf_finD
#print axioms Found.Pnp258.cf_hb
#print axioms Found.Pnp258.cf_r1
#print axioms Found.Pnp258.cf_sum
#print axioms Found.Pnp258.cf_dgF
#print axioms Found.Pnp258.sum_eq
