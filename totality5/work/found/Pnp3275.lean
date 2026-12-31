/-
  T330 piece 3275. found/Pnp3275 -- H67 route (i), MagU piece MU3c-28b-6r16g-4a: the seed-index list as a program.
  The loop start of cf_loopG8 holds the code cList id (seedL tr M) of the indices 0, ..., M - 1. sStep maps
  enc (tr (j + 1)) acc to enc (tr j) (enc (tr j) acc); from enc (tr (j + i)) acc, i steps give enc (tr j) (cApp (F j i) acc)
  with F j i = [tr j, ..., tr (j + i - 1)] (iter_sStep), so M steps from enc (tr M) [] leave the code of seedL tr M in
  the second part (seed_out). Every state on the way has length at most 2|z|^2 + 4|z| + 2 when M <= |z|
  (st_len), so the list is one program (cf_seedL).
    * sStep, cf_sStep, sStep_val, cApp, F, seedL_congr, cApp_snoc, cApp_nil, iter_sStep, seed_out, len_cApp, len_F, st_len, BS,
      cf_seedL.
  CIC dependence: none.
-/
import found.Pnp3271
import found.Pnp3004
namespace Found.Pnp3275
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp3 (PE pe)
open Found.Owf9 (tl)
open Found.Owf140 (enc_len)
open Found.Owf219 (CompF cf_comp cf_mono cf_ext)
open Found.Owf215 (iterL)
open Found.Owf274 (cf_cons2)
open Found.Owf275 (cf_tl2)
open Found.Pnp614 (cList)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp2181 (sET sET_enc cf_sET)
open Found.Pnp3112 (seedL)

/-- one step: count down and put the count in front. -/
def sStep (s : List Bool) : List Bool := enc (tl (fET s)) (enc (tl (fET s)) (sET s))

theorem cf_sStep : CompF (fun _ => True) sStep := by
  have c1 : CompF (fun _ => True) (fun s => tl (fET s)) := cf_tl2 _ fET cf_fET
  exact cf_cons2 _ _ _ c1 (cf_cons2 _ _ _ c1 cf_sET)

theorem sStep_val (j : Nat) (acc : List Bool) : sStep (enc (tr (j + 1)) acc) = enc (tr j) (enc (tr j) acc) := by
  show enc (tl (fET (enc (tr (j + 1)) acc))) (enc (tl (fET (enc (tr (j + 1)) acc))) (sET (enc (tr (j + 1)) acc))) = _
  rw [fET_enc, sET_enc]
  rfl

/-- codes of a list put in front of acc. -/
def cApp : List (List Bool) -> List Bool -> List Bool
  | [], acc => acc
  | a :: l, acc => enc a (cApp l acc)

/-- the indices j, ..., j + i - 1. -/
def F (j i : Nat) : List (List Bool) := seedL (fun k => tr (j + k)) i

theorem seedL_congr (f g : Nat -> List Bool) (h : forall k, f k = g k) : forall M : Nat, seedL f M = seedL g M
  | 0 => rfl
  | M + 1 => by
    show seedL f M ++ [f M] = seedL g M ++ [g M]
    rw [seedL_congr f g h M, h M]

theorem cApp_snoc (a : List Bool) (acc : List Bool) : forall l : List (List Bool), cApp (l ++ [a]) acc = cApp l (enc a acc)
  | [] => rfl
  | b :: l => by
    show enc b (cApp (l ++ [a]) acc) = enc b (cApp l (enc a acc))
    rw [cApp_snoc a acc l]

theorem cApp_nil : forall l : List (List Bool), cApp l [] = cList (fun x => x) l
  | [] => rfl
  | a :: l => by
    show enc a (cApp l []) = enc a (cList (fun x => x) l)
    rw [cApp_nil l]

/-- **i steps.** -/
theorem iter_sStep (j : Nat) : forall (i : Nat) (acc : List Bool),
    iterL sStep i (enc (tr (j + i)) acc) = enc (tr j) (cApp (F j i) acc)
  | 0, acc => rfl
  | i + 1, acc => by
    show iterL sStep i (sStep (enc (tr ((j + i) + 1)) acc)) = enc (tr j) (cApp (F j i ++ [tr (j + i)]) acc)
    rw [sStep_val, cApp_snoc]
    exact iter_sStep j i (enc (tr (j + i)) acc)

/-- **M steps from enc (tr M) [] leave the code of seedL tr M.** -/
theorem seed_out (M : Nat) : sET (iterL sStep M (enc (tr M) [])) = cList (fun x => x) (seedL tr M) := by
  have h := iter_sStep 0 M []
  rw [Nat.zero_add] at h
  rw [h, sET_enc, cApp_nil]
  exact congrArg (cList (fun x => x)) (seedL_congr _ _ (fun k => congrArg tr (Nat.zero_add k)) M)

theorem len_cApp (acc : List Bool) : forall l : List (List Bool), (cApp l acc).length = (cApp l []).length + acc.length
  | [] => (Nat.zero_add _).symm
  | a :: l => by
    show (enc a (cApp l acc)).length = (enc a (cApp l [])).length + acc.length
    rw [enc_len, enc_len, len_cApp acc l]
    exact Found.Pnp3004.e5 a.length (cApp l []).length acc.length

theorem len_F (j : Nat) : forall i : Nat, (cApp (F j i) []).length <= i * (2 * (j + i) + 2)
  | 0 => by rw [Nat.zero_mul]; exact Nat.le_refl 0
  | i + 1 => by
    show (cApp (F j i ++ [tr (j + i)]) []).length <= (i + 1) * (2 * (j + (i + 1)) + 2)
    rw [cApp_snoc, len_cApp, enc_len, Found.Pnp23.tr_len]
    have h1 : (cApp (F j i) []).length <= i * (2 * (j + (i + 1)) + 2) :=
      Nat.le_trans (len_F j i) (Nat.mul_le_mul_left i (Nat.add_le_add_right (Nat.mul_le_mul_left 2
        (Nat.add_le_add_left (Nat.le_succ i) j)) 2))
    have h2 : (j + i) + (j + i) + 2 + ([] : List Bool).length <= 2 * (j + (i + 1)) + 2 := by
      show (j + i) + (j + i) + 2 + 0 <= 2 * (j + (i + 1)) + 2
      have e : 2 * (j + (i + 1)) + 2 = (j + i) + (j + i) + 2 + 2 := by lib_nat
      rw [e]
      exact Nat.le_add_right _ 2
    have e2 : (i + 1) * (2 * (j + (i + 1)) + 2) = i * (2 * (j + (i + 1)) + 2) + (2 * (j + (i + 1)) + 2) := by lib_nat
    rw [e2]
    exact Nat.add_le_add h1 h2

/-- the trajectory polynomial 2x^2 + 4x + 2. -/
def BS : PE := .add (.mul (.mul (.c 2) .x) .x) (.add (.mul (.c 4) .x) (.c 2))

theorem st_ar (j i M n : Nat) (hM : j + i = M) (hn : M <= n) :
    2 * j + 2 + i * (2 * (j + i) + 2) <= 2 * n * n + (4 * n + 2) := by
  have hi : i <= n := Nat.le_trans (Nat.le_trans (Nat.le_add_left i j) (Nat.le_of_eq hM)) hn
  have hj : j <= n := Nat.le_trans (Nat.le_trans (Nat.le_add_right j i) (Nat.le_of_eq hM)) hn
  have hji : j + i <= n := Nat.le_trans (Nat.le_of_eq hM) hn
  have a1 : i * (2 * (j + i) + 2) <= n * (2 * n + 2) := Nat.mul_le_mul hi (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hji) 2)
  have a2 : 2 * j + 2 <= 2 * n + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hj) 2
  have e : 2 * n * n + (4 * n + 2) = (2 * n + 2) + n * (2 * n + 2) := by lib_nat
  rw [e]
  exact Nat.add_le_add a2 a1

/-- **every state on the way is short.** -/
theorem st_len (M n : Nat) (hn : M <= n) (i : Nat) (hi : i <= M) :
    (iterL sStep i (enc (tr M) [])).length <= pe BS n := by
  match Nat.le.dest hi with
  | ⟨j, hij⟩ =>
    have hM : j + i = M := (Nat.add_comm j i).trans hij
    rw [<- hM, iter_sStep j i [], enc_len, Found.Pnp23.tr_len]
    show j + j + 2 + (cApp (F j i) []).length <= 2 * n * n + (4 * n + 2)
    have e : j + j + 2 = 2 * j + 2 := by lib_nat
    rw [e]
    exact Nat.le_trans (Nat.add_le_add_left (len_F j i) _) (st_ar j i M n hM hn)

/-- **the seed-index list is one program** when M is given in unary and M <= |z|. -/
theorem cf_seedL (R : List Bool -> Prop) (mf : List Bool -> List Bool) (Mz : List Bool -> Nat) (cm : CompF R mf)
    (hm : forall z, R z -> mf z = tr (Mz z)) (hMz : forall z, R z -> Mz z <= z.length) :
    CompF R (fun z => cList (fun x => x) (seedL tr (Mz z))) := by
  have c0 : CompF R (fun z => enc (mf z) []) := cf_cons2 R _ _ cm (Found.Pnp271.cf_const R [])
  have cI : CompF R (fun z => iterL sStep (Mz z) (enc (mf z) [])) :=
    Found.Owf229.cf_iterG R (fun _ => True) sStep (fun z => enc (mf z) []) mf Mz cf_sStep c0 cm hm BS
      (fun z hz i hi => by
        refine ⟨True.intro, ?_⟩
        rw [hm z hz]
        exact st_len (Mz z) z.length (hMz z hz) i (Nat.le_of_lt hi))
  have cO : CompF R (fun z => sET (iterL sStep (Mz z) (enc (mf z) []))) :=
    cf_comp R (fun _ => True) _ sET cI cf_sET (fun _ _ => True.intro)
  exact cf_ext R _ _ cO (fun z hz => by rw [hm z hz]; exact (seed_out (Mz z)).symm)

end Found.Pnp3275

#print axioms Found.Pnp3275.cf_sStep
#print axioms Found.Pnp3275.sStep_val
#print axioms Found.Pnp3275.seedL_congr
#print axioms Found.Pnp3275.cApp_snoc
#print axioms Found.Pnp3275.cApp_nil
#print axioms Found.Pnp3275.iter_sStep
#print axioms Found.Pnp3275.seed_out
#print axioms Found.Pnp3275.len_cApp
#print axioms Found.Pnp3275.len_F
#print axioms Found.Pnp3275.st_ar
#print axioms Found.Pnp3275.st_len
#print axioms Found.Pnp3275.cf_seedL
