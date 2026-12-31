/-
  T330 piece 3616. found/Pnp3616 -- H67 route (i), step 8f-7v (path P6, start state): a seed list built from a context.
  The seedless start state of the decider holds the list [iP L l 0, ..., iP L l (M-1)], whose items depend on the index
  and on the parameters L, l. This piece generalizes the seed-index program of Pnp3275: for a total program h and a
  context c, iterating cStep h from enc 1^M (enc c []) prepends h (enc 1^j c) for j = M-1, ..., 0 (iter_c), so the
  list [h (enc 1^0 c), ..., h (enc 1^(M-1) c)] is read off at the end (seedC_out). When the items have length at most W
  and the trajectory bound holds, the list is one program (cf_seedC).
    * cStep, cf_cStep, cStep_val, G, iter_c, seedC_out, lenG, cf_seedC.
  CIC dependence: none.
-/
import found.Pnp3275
import found.Owf229
namespace Found.Pnp3616
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp3 (PE pe)
open Found.Owf9 (tl)
open Found.Owf140 (enc_len)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Owf215 (iterL)
open Found.Owf274 (cf_cons2)
open Found.Owf275 (cf_tl2)
open Found.Pnp614 (cList)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp2181 (sET sET_enc cf_sET)
open Found.Pnp3112 (seedL)
open Found.Pnp3275 (cApp cApp_snoc cApp_nil seedL_congr len_cApp)

/-- one step: count down and prepend the item of the new index. -/
def cStep (h : List Bool -> List Bool) (s : List Bool) : List Bool :=
  enc (tl (fET s)) (enc (fET (sET s)) (enc (h (enc (tl (fET s)) (fET (sET s)))) (sET (sET s))))

theorem cf_cStep (h : List Bool -> List Bool) (ch : CompF (fun _ => True) h) : CompF (fun _ => True) (cStep h) := by
  have c1 : CompF (fun _ => True) (fun s => tl (fET s)) := cf_tl2 _ fET cf_fET
  have c2 : CompF (fun _ => True) (fun s => fET (sET s)) := cf_comp _ (fun _ => True) sET fET cf_sET cf_fET (fun _ _ => True.intro)
  have c3 : CompF (fun _ => True) (fun s => sET (sET s)) := cf_comp _ (fun _ => True) sET sET cf_sET cf_sET (fun _ _ => True.intro)
  have c4 : CompF (fun _ => True) (fun s => h (enc (tl (fET s)) (fET (sET s)))) :=
    cf_comp _ (fun _ => True) (fun s => enc (tl (fET s)) (fET (sET s))) h (cf_cons2 _ _ _ c1 c2) ch (fun _ _ => True.intro)
  exact cf_cons2 _ _ _ c1 (cf_cons2 _ _ _ c2 (cf_cons2 _ _ _ c4 c3))

theorem cStep_val (h : List Bool -> List Bool) (j : Nat) (c acc : List Bool) :
    cStep h (enc (tr (j + 1)) (enc c acc)) = enc (tr j) (enc c (enc (h (enc (tr j) c)) acc)) := by
  show enc (tl (fET (enc (tr (j + 1)) (enc c acc)))) (enc (fET (sET (enc (tr (j + 1)) (enc c acc))))
    (enc (h (enc (tl (fET (enc (tr (j + 1)) (enc c acc)))) (fET (sET (enc (tr (j + 1)) (enc c acc))))))
      (sET (sET (enc (tr (j + 1)) (enc c acc)))))) = _
  rw [fET_enc, sET_enc, fET_enc, sET_enc]
  rfl

/-- the items of the indices j, ..., j + i - 1. -/
def G (h : List Bool -> List Bool) (c : List Bool) (j i : Nat) : List (List Bool) := seedL (fun k => h (enc (tr (j + k)) c)) i

/-- **i steps.** -/
theorem iter_c (h : List Bool -> List Bool) (c : List Bool) (j : Nat) : forall (i : Nat) (acc : List Bool),
    iterL (cStep h) i (enc (tr (j + i)) (enc c acc)) = enc (tr j) (enc c (cApp (G h c j i) acc))
  | 0, _ => rfl
  | i + 1, acc => by
    show iterL (cStep h) i (cStep h (enc (tr ((j + i) + 1)) (enc c acc))) =
      enc (tr j) (enc c (cApp (G h c j i ++ [h (enc (tr (j + i)) c)]) acc))
    rw [cStep_val, cApp_snoc]
    exact iter_c h c j i (enc (h (enc (tr (j + i)) c)) acc)

/-- **M steps from enc 1^M (enc c []) leave the item list.** -/
theorem seedC_out (h : List Bool -> List Bool) (c : List Bool) (M : Nat) :
    sET (sET (iterL (cStep h) M (enc (tr M) (enc c [])))) = cList (fun x => x) (seedL (fun k => h (enc (tr k) c)) M) := by
  have e := iter_c h c 0 M []
  rw [Nat.zero_add] at e
  rw [e, sET_enc, sET_enc, cApp_nil]
  exact congrArg (cList (fun x => x)) (seedL_congr _ _ (fun k => congrArg (fun t => h (enc (tr t) c)) (Nat.zero_add k)) M)

/-- **the item list is short when every item is.** -/
theorem lenG (h : List Bool -> List Bool) (c : List Bool) (j W : Nat) : forall i : Nat,
    (forall k, k < i -> (h (enc (tr (j + k)) c)).length <= W) -> (cApp (G h c j i) []).length <= i * (W + W + 2)
  | 0, _ => by rw [Nat.zero_mul]; exact Nat.le_refl 0
  | i + 1, hk => by
    show (cApp (G h c j i ++ [h (enc (tr (j + i)) c)]) []).length <= (i + 1) * (W + W + 2)
    rw [cApp_snoc, len_cApp, enc_len]
    have a1 := lenG h c j W i (fun k hki => hk k (Nat.lt_succ_of_lt hki))
    have a2 := hk i (Nat.lt_succ_self i)
    have e : (i + 1) * (W + W + 2) = i * (W + W + 2) + (W + W + 2) := Nat.succ_mul i (W + W + 2)
    rw [e]
    exact Nat.add_le_add a1 (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add a2 a2) 2) 0)

/-- **the seed list with a context is one program.** -/
theorem cf_seedC (R : List Bool -> Prop) (h : List Bool -> List Bool) (ch : CompF (fun _ => True) h)
    (c : List Bool -> List Bool) (cc : CompF R c) (Mz : List Bool -> Nat) (cM : CompF R (fun z => tr (Mz z)))
    (W : List Bool -> Nat) (hW : forall z, R z -> forall k, k < Mz z -> (h (enc (tr k) (c z))).length <= W z)
    (B : PE) (hB : forall z, R z -> (Mz z + Mz z + 2) + ((c z).length + (c z).length + 2 + Mz z * (W z + W z + 2)) <= pe B z.length) :
    CompF R (fun z => cList (fun x => x) (seedL (fun k => h (enc (tr k) (c z))) (Mz z))) := by
  have c0 : CompF R (fun z => enc (tr (Mz z)) (enc (c z) [])) :=
    cf_cons2 R _ _ cM (cf_cons2 R _ _ cc (Found.Pnp271.cf_const R []))
  have cI : CompF R (fun z => iterL (cStep h) (Mz z) (enc (tr (Mz z)) (enc (c z) []))) :=
    Found.Owf229.cf_iterG R (fun _ => True) (cStep h) (fun z => enc (tr (Mz z)) (enc (c z) [])) (fun z => tr (Mz z)) Mz
      (cf_cStep h ch) c0 cM (fun _ _ => rfl) B
      (fun z hz i hi => by
        refine ⟨True.intro, ?_⟩
        match Nat.le.dest (Nat.le_of_lt hi) with
        | ⟨j, hij⟩ =>
          have hM : j + i = Mz z := (Nat.add_comm j i).trans hij
          rw [← hM, iter_c h (c z) j i [], enc_len, enc_len, Found.Pnp23.tr_len]
          have hk : forall k, k < i -> (h (enc (tr (j + k)) (c z))).length <= W z := fun k hk =>
            hW z hz (j + k) (by rw [← hM]; exact Nat.add_lt_add_left hk j)
          have a1 := lenG h (c z) j (W z) i hk
          have hj : j <= j + i := Nat.le_add_right j i
          have hi' : i <= j + i := Nat.le_add_left i j
          have b := hB z hz
          rw [← hM] at b
          refine Nat.le_trans ?_ b
          exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hj hj) 2)
            (Nat.add_le_add_left (Nat.le_trans a1 (Nat.mul_le_mul_right _ hi')) _))
  have cO : CompF R (fun z => sET (sET (iterL (cStep h) (Mz z) (enc (tr (Mz z)) (enc (c z) []))))) :=
    cf_comp R (fun _ => True) _ (fun s => sET (sET s)) cI
      (cf_comp _ (fun _ => True) sET sET cf_sET cf_sET (fun _ _ => True.intro)) (fun _ _ => True.intro)
  exact cf_ext R _ _ cO (fun z _ => (seedC_out h (c z) (Mz z)).symm)

end Found.Pnp3616

#print axioms Found.Pnp3616.cf_cStep
#print axioms Found.Pnp3616.cStep_val
#print axioms Found.Pnp3616.iter_c
#print axioms Found.Pnp3616.seedC_out
#print axioms Found.Pnp3616.lenG
#print axioms Found.Pnp3616.cf_seedC
