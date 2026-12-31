/-
  T330 piece 3269. found/Pnp3269 -- H67 route (i), MagU piece MU3c-28b-6r16g-2: size bounds on the loop layout. On an
  input z = enc (cList xs) (enc C (enc (cList ys) [])) (the layout of Pnp3265): the number of seeds is at most |z|
  (len_xsZ), every point is at most |z| long (len_ysZ), and the loop skeleton st (cList xs) C (enc (cList ys) []) []
  is at most 2|z| long (len_stZ). These are the hypotheses hA, hY/hYb and hS of cf_loopG8 (Pnp3238) with the
  polynomials x, x and 2x.
    * len_cnt, st_len_ar, len_st, len_xsZ, len_ysZ, len_stZ.
  CIC dependence: none.
-/
import found.Pnp3265
import found.Pnp3131
namespace Found.Pnp3269
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Owf140 (enc_len)
open Found.Pnp614 (cList)
open Found.Pnp261 (fET fET_enc)
open Found.Pnp2181 (sET sET_enc)
open Found.Pnp3069 (st)
open Found.Pnp3078 (unL_cList len_fst len_snd len_snd_lt)
open Found.Pnp3265 (xsZ ysZ len_A len_P)

/-- the number of words is at most the code length. -/
theorem len_cnt : forall l : List (List Bool), l.length <= (cList (fun x => x) l).length
  | [] => Nat.le_refl 0
  | a :: l => Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (len_cnt l) (len_snd_lt a (cList (fun x => x) l)))

theorem st_len_ar (x c q : Nat) :
    (x + x + 2 + (0 + 0 + 2 + c)) + (x + x + 2 + (0 + 0 + 2 + c)) + 2 + (q + q + 2 + 0) + (c + c + q + q) =
      2 * (x + x + 2 + (c + c + 2 + (q + q + 2 + 0))) := by lib_nat

theorem len_st (X C Q : List Bool) :
    (st X C (enc Q []) []).length + (C.length + C.length + Q.length + Q.length) = 2 * (enc X (enc C (enc Q []))).length := by
  show (enc (enc X (enc [] C)) (enc Q [])).length + (C.length + C.length + Q.length + Q.length) =
    2 * (enc X (enc C (enc Q []))).length
  rw [enc_len, enc_len, enc_len, enc_len, enc_len, enc_len, enc_len]
  exact st_len_ar X.length C.length Q.length

section
variable (xs ys : List (List Bool)) (C : List Bool)

/-- **the number of seeds is at most the input length.** -/
theorem len_xsZ : (xsZ (enc (cList (fun x => x) xs) (enc C (enc (cList (fun x => x) ys) [])))).length <=
    (enc (cList (fun x => x) xs) (enc C (enc (cList (fun x => x) ys) []))).length := by
  have hx : xsZ (enc (cList (fun x => x) xs) (enc C (enc (cList (fun x => x) ys) []))) = xs := by
    show Found.Pnp3078.unL _ (fET (enc (cList (fun x => x) xs) (enc C (enc (cList (fun x => x) ys) [])))) = xs
    rw [fET_enc]
    exact unL_cList xs _ (len_A _ _ _)
  rw [hx]
  exact Nat.le_trans (len_cnt xs) (len_A _ _ _)

/-- **every point is at most the input length.** -/
theorem len_ysZ (y : List Bool) (hy : List.Mem y (ysZ (enc (cList (fun x => x) xs) (enc C (enc (cList (fun x => x) ys) []))))) :
    y.length <= (enc (cList (fun x => x) xs) (enc C (enc (cList (fun x => x) ys) []))).length := by
  have he : ysZ (enc (cList (fun x => x) xs) (enc C (enc (cList (fun x => x) ys) []))) = ys := by
    show Found.Pnp3078.unL _ (fET (sET (sET (enc (cList (fun x => x) xs) (enc C (enc (cList (fun x => x) ys) [])))))) = ys
    rw [sET_enc, sET_enc, fET_enc]
    exact unL_cList ys _ (len_P _ _ _ _)
  rw [he] at hy
  exact Nat.le_trans (Found.Pnp3131.mem_cl hy) (len_P _ _ _ _)

/-- **the loop skeleton is at most twice the input length.** -/
theorem len_stZ : (st (cList (fun x => x) xs) C (enc (cList (fun x => x) ys) []) []).length <=
    2 * (enc (cList (fun x => x) xs) (enc C (enc (cList (fun x => x) ys) []))).length := by
  rw [<- len_st]
  exact Nat.le_add_right _ _

end

end Found.Pnp3269

#print axioms Found.Pnp3269.len_cnt
#print axioms Found.Pnp3269.st_len_ar
#print axioms Found.Pnp3269.len_st
#print axioms Found.Pnp3269.len_xsZ
#print axioms Found.Pnp3269.len_ysZ
#print axioms Found.Pnp3269.len_stZ
