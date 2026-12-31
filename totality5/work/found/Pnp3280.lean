/-
  T330 piece 3280. found/Pnp3280 -- chain 3, step C3-7 s4 (18t-7c-2): the code of rng n as a program. The front
  environment starts with the value list rng (q + 1) = [0, ..., q]. vStep maps enc (tr (j + 1)) acc to
  enc (tr j) (enc (cV (vcN j)) acc) (vStep_val); from enc (tr n) NIL, n steps leave cV (vcL vcN (rng n)) in the second
  part (rng_out). Every state has length at most 12|z|^2 + 8|z| + 4 when n <= |z| (stR_len), so the list code is one
  program (cf_rngC).
    * tl_len, len_vcN, SU, vStep, cf_vStep, vStep_val, G, iter_vStep, app_nil', rng_cApp, rng_out, len_G, BR, stR_ar,
      stR_len, cf_rngC.
  CIC dependence: none.
-/
import found.Pnp3278
import found.Pnp2992
namespace Found.Pnp3280
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr tr_len)
open Found.Pnp3 (PE pe)
open Found.Pnp2965 (cV NIL)
open Found.Pnp2968
open Found.Owf9 (tl)
open Found.Owf140 (enc_len app_assoc')
open Found.Owf219 (CompF cf_comp cf_mono cf_ext)
open Found.Owf215 (iterL)
open Found.Owf274 (cf_cons2)
open Found.Owf275 (cf_tl2)
open Found.Pnp271 (cf_const)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp2181 (sET sET_enc cf_sET)
open Found.Pnp3112 (seedL)
open Found.Pnp3275 (cApp cApp_snoc len_cApp seedL_congr)

theorem tl_len : forall x : List Bool, (tl x).length <= x.length
  | [] => Nat.le_refl 0
  | _ :: s => Nat.le_succ s.length

theorem len_vcN (k : Nat) : (cV (vcN k)).length = 6 * k + 2 := by
  rw [<- Found.Pnp3278.iter_nStep k]
  exact Found.Pnp3278.len_iter k

/-- states of the form enc (tr j) acc. -/
def SU (s : List Bool) : Prop := Exists fun j : Nat => Exists fun acc : List Bool => s = enc (tr j) acc

/-- one step: count down and put the code of the new count in front. -/
def vStep (s : List Bool) : List Bool := enc (tl (fET s)) (enc (cV (vcN (tl (fET s)).length)) (sET s))

theorem cf_vStep : CompF SU vStep := by
  have c1 : CompF SU (fun s => tl (fET s)) := cf_tl2 SU fET (cf_mono _ SU fET cf_fET (fun _ _ => True.intro))
  have c2 : CompF SU (fun s => cV (vcN (tl (fET s)).length)) :=
    Found.Pnp3278.cf_vcN SU (fun s => tl (fET s)) (fun s => (tl (fET s)).length) c1
      (fun s hs => match hs with
        | ⟨j, acc, e⟩ => by rw [e, fET_enc, Found.Owf272.tl_tr, tr_len])
      (fun s hs => match hs with
        | ⟨j, acc, e⟩ => by
          rw [e, fET_enc, enc_len]
          exact Nat.le_trans (tl_len (tr j)) (Nat.le_trans (Nat.le_add_right _ _)
            (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ _))))
  exact cf_cons2 SU _ _ c1 (cf_cons2 SU _ _ c2 (cf_mono _ SU sET cf_sET (fun _ _ => True.intro)))

theorem vStep_val (j : Nat) (acc : List Bool) : vStep (enc (tr (j + 1)) acc) = enc (tr j) (enc (cV (vcN j)) acc) := by
  show enc (tl (fET (enc (tr (j + 1)) acc))) (enc (cV (vcN (tl (fET (enc (tr (j + 1)) acc))).length))
    (sET (enc (tr (j + 1)) acc))) = _
  rw [fET_enc, sET_enc]
  show enc (tr j) (enc (cV (vcN (tr j).length)) acc) = _
  rw [tr_len]

/-- the codes of j, ..., j + i - 1. -/
def G (j i : Nat) : List (List Bool) := seedL (fun k => cV (vcN (j + k))) i

/-- **i steps.** -/
theorem iter_vStep (j : Nat) : forall (i : Nat) (acc : List Bool),
    iterL vStep i (enc (tr (j + i)) acc) = enc (tr j) (cApp (G j i) acc)
  | 0, acc => rfl
  | i + 1, acc => by
    show iterL vStep i (vStep (enc (tr ((j + i) + 1)) acc)) = enc (tr j) (cApp (G j i ++ [cV (vcN (j + i))]) acc)
    rw [vStep_val, cApp_snoc]
    exact iter_vStep j i (enc (cV (vcN (j + i))) acc)

theorem app_nil' : forall l : List Nat, l ++ [] = l
  | [] => rfl
  | a :: l => congrArg (List.cons a) (app_nil' l)

theorem rng_cApp : forall (n : Nat) (m : List Nat),
    cApp (seedL (fun k => cV (vcN k)) n) (cV (vcL vcN m)) = cV (vcL vcN (LibSum.rng n ++ m))
  | 0, _ => rfl
  | n + 1, m => by
    show cApp (seedL (fun k => cV (vcN k)) n ++ [cV (vcN n)]) (cV (vcL vcN m)) = cV (vcL vcN ((LibSum.rng n ++ [n]) ++ m))
    rw [cApp_snoc, Found.Pnp2992.app_assoc']
    exact rng_cApp n (n :: m)

/-- **n steps from enc (tr n) NIL leave the code of rng n.** -/
theorem rng_out (n : Nat) : sET (iterL vStep n (enc (tr n) NIL)) = cV (vcL vcN (LibSum.rng n)) := by
  have h := iter_vStep 0 n NIL
  rw [Nat.zero_add] at h
  rw [h, sET_enc]
  have e : G 0 n = seedL (fun k => cV (vcN k)) n := seedL_congr _ _ (fun k => congrArg (fun a => cV (vcN a)) (Nat.zero_add k)) n
  rw [e]
  have r := rng_cApp n []
  rw [app_nil'] at r
  exact r

theorem len_G (j : Nat) : forall i : Nat, (cApp (G j i) []).length <= i * (12 * (j + i) + 6)
  | 0 => by rw [Nat.zero_mul]; exact Nat.le_refl 0
  | i + 1 => by
    show (cApp (G j i ++ [cV (vcN (j + i))]) []).length <= (i + 1) * (12 * (j + (i + 1)) + 6)
    rw [cApp_snoc, len_cApp, enc_len, len_vcN]
    have h1 : (cApp (G j i) []).length <= i * (12 * (j + (i + 1)) + 6) :=
      Nat.le_trans (len_G j i) (Nat.mul_le_mul_left i (Nat.add_le_add_right (Nat.mul_le_mul_left 12
        (Nat.add_le_add_left (Nat.le_succ i) j)) 6))
    have h2 : (6 * (j + i) + 2) + (6 * (j + i) + 2) + 2 + ([] : List Bool).length <= 12 * (j + (i + 1)) + 6 := by
      show (6 * (j + i) + 2) + (6 * (j + i) + 2) + 2 + 0 <= 12 * (j + (i + 1)) + 6
      have e : 12 * (j + (i + 1)) + 6 = (6 * (j + i) + 2) + (6 * (j + i) + 2) + 2 + 0 + 12 := by lib_nat
      rw [e]
      exact Nat.le_add_right _ 12
    have e2 : (i + 1) * (12 * (j + (i + 1)) + 6) = i * (12 * (j + (i + 1)) + 6) + (12 * (j + (i + 1)) + 6) := by lib_nat
    rw [e2]
    exact Nat.add_le_add h1 h2

/-- the trajectory polynomial 12x^2 + 8x + 4. -/
def BR : PE := .add (.mul (.mul (.c 12) .x) .x) (.add (.mul (.c 8) .x) (.c 4))

theorem stR_ar (j i n x : Nat) (hM : j + i = n) (hn : n <= x) :
    j + j + 2 + (i * (12 * (j + i) + 6) + 2) <= 12 * x * x + (8 * x + 4) := by
  have hi : i <= x := Nat.le_trans (Nat.le_trans (Nat.le_add_left i j) (Nat.le_of_eq hM)) hn
  have hj : j <= x := Nat.le_trans (Nat.le_trans (Nat.le_add_right j i) (Nat.le_of_eq hM)) hn
  have hji : j + i <= x := Nat.le_trans (Nat.le_of_eq hM) hn
  have a1 : i * (12 * (j + i) + 6) <= x * (12 * x + 6) :=
    Nat.mul_le_mul hi (Nat.add_le_add_right (Nat.mul_le_mul_left 12 hji) 6)
  have a2 : j + j + 2 <= x + x + 2 := Nat.add_le_add_right (Nat.add_le_add hj hj) 2
  have e : 12 * x * x + (8 * x + 4) = (x + x + 2) + (x * (12 * x + 6) + 2) := by lib_nat
  rw [e]
  exact Nat.add_le_add a2 (Nat.add_le_add_right a1 2)

/-- **every state on the way is short and of the form enc (tr j) acc.** -/
theorem stR_len (n x : Nat) (hn : n <= x) (i : Nat) (hi : i <= n) :
    SU (iterL vStep i (enc (tr n) NIL)) /\ (iterL vStep i (enc (tr n) NIL)).length <= pe BR x := by
  match Nat.le.dest hi with
  | ⟨j, hij⟩ =>
    have hM : j + i = n := (Nat.add_comm j i).trans hij
    rw [<- hM, iter_vStep j i NIL]
    refine ⟨⟨j, _, rfl⟩, ?_⟩
    rw [enc_len, tr_len, len_cApp]
    show j + j + 2 + ((cApp (G j i) []).length + 2) <= 12 * x * x + (8 * x + 4)
    exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right (len_G j i) 2) _) (stR_ar j i n x hM hn)

/-- **the code of rng n is one program** when n is given in unary and n <= |z|. -/
theorem cf_rngC (R : List Bool -> Prop) (nf : List Bool -> List Bool) (nz : List Bool -> Nat) (cn : CompF R nf)
    (hn : forall z, R z -> nf z = tr (nz z)) (hle : forall z, R z -> nz z <= z.length) :
    CompF R (fun z => cV (vcL vcN (LibSum.rng (nz z)))) := by
  have c0 : CompF R (fun z => enc (nf z) NIL) := cf_cons2 R _ _ cn (cf_const R NIL)
  have cI : CompF R (fun z => iterL vStep (nz z) (enc (nf z) NIL)) :=
    Found.Owf229.cf_iterG R SU vStep (fun z => enc (nf z) NIL) nf nz cf_vStep c0 cn hn BR
      (fun z hz i hi => by
        rw [hn z hz]
        exact stR_len (nz z) z.length (hle z hz) i (Nat.le_of_lt hi))
  have cO : CompF R (fun z => sET (iterL vStep (nz z) (enc (nf z) NIL))) :=
    cf_comp R (fun _ => True) _ sET cI cf_sET (fun _ _ => True.intro)
  exact cf_ext R _ _ cO (fun z hz => by rw [hn z hz]; exact (rng_out (nz z)).symm)

end Found.Pnp3280

#print axioms Found.Pnp3280.tl_len
#print axioms Found.Pnp3280.len_vcN
#print axioms Found.Pnp3280.cf_vStep
#print axioms Found.Pnp3280.vStep_val
#print axioms Found.Pnp3280.iter_vStep
#print axioms Found.Pnp3280.app_nil'
#print axioms Found.Pnp3280.rng_cApp
#print axioms Found.Pnp3280.rng_out
#print axioms Found.Pnp3280.len_G
#print axioms Found.Pnp3280.stR_ar
#print axioms Found.Pnp3280.stR_len
#print axioms Found.Pnp3280.cf_rngC
