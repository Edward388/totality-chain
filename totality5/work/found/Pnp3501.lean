/-
  T330 piece 3501. found/Pnp3501 -- chain 3, step c5d-12d: the value bound of the seed-product term over the layer list.
  pfS = prodT (vecsT ST (glOfT S R ps kd B (tFS Lm S) (Lm + 1))) is the seed-product term pfT (Pnp3342) with the
  slot count written through the slot list (Pnp3487). A vector nthG [] ST k is the default [] or an entry of ST
  (nthG_or, via the drops being suffixes), so every vector has at most a entries coding at most e when the entries of
  ST do (vec_ok); there are Lm + 1 vectors, one per layer. So with the layer list below Wg c (Pnp3488 vb_glS), ST below
  s0, (c + 1)(2 s0 + 2) + 2 <= W and pB a e (c + 1) <= W (Pnp3500), the whole term stays below W (vb_pfS).
    * tl_suf, drop_suf, nthG_or, len_vecsOf, vec_ok, vec_code, pfS, vb_pfS.
  CIC dependence: none.
-/
import found.Pnp3488
import found.Pnp3499
import found.Pnp3500
import found.Pnp3248
namespace Found.Pnp3501
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2965 (cV)
open Found.Pnp3001 (VB vb_res)
open Found.Pnp3248 (vb_mono)
open Found.Pnp2999 (AllLe vcL_le)
open Found.Pnp3155 (code_mem code_nil_le)
open Found.Pnp3306 (glTy encGL glOfT)
open Found.Pnp3304 (slTy encSl)
open Found.Pnp3310 (vTy nthG vecsT)
open Found.Pnp3311 (tTy prodT)
open Found.Pnp3479 (Suf)
open Found.Pnp3487 (tFS den_glS)
open Found.Pnp3488 (Wg vb_glS)
open Found.Pnp3500 (pB prod_code allLe_mem)
open LibAccTimedSlots (Slot)
open LibAccToLC (toSlots)
open LibAccToLCGL (glOf len_glOf)
open LibAccMixedField (vecsOf)

theorem tl_suf {A : Type} (a : List A) : forall u : List A, Suf u a -> Suf (lcase [] (fun _ tl => tl) u) a
  | [], _ => ⟨a, Found.Pnp2996.appG_nil a⟩
  | x :: tl, ⟨v, e⟩ => ⟨v ++ [x], (Found.Pnp2996.appG_assoc v [x] tl).trans e⟩

theorem drop_suf {A : Type} (a : List A) : forall i : Nat, Suf (nrec a (fun _ acc => lcase [] (fun _ tl => tl) acc) i) a
  | 0 => ⟨[], rfl⟩
  | i + 1 => tl_suf a _ (drop_suf a i)

/-- **an entry read by nthG is the default or an entry of the list.** -/
theorem nthG_or {A : Type} (d : A) (a : List A) (i : Nat) : Or (nthG d a i = d) (List.Mem (nthG d a i) a) := by
  show Or (lcase d (fun x _ => x) (nrec a (fun _ acc => lcase [] (fun _ tl => tl) acc) i) = d)
    (List.Mem (lcase d (fun x _ => x) (nrec a (fun _ acc => lcase [] (fun _ tl => tl) acc) i)) a)
  match nrec a (fun _ acc => lcase [] (fun _ tl => tl) acc) i, drop_suf a i with
  | [], _ => exact Or.inl rfl
  | x :: tl, ⟨v, e⟩ => exact Or.inr (e ▸ Found.Pnp3479.mem_suf x tl v)

theorem len_vecsOf (F : Nat -> List (List (List Nat))) :
    forall Gl : List (List LibAccLayerC.LG × Nat × Nat × Nat), (vecsOf F Gl).length = Gl.length
  | [] => rfl
  | _ :: Gl => congrArg Nat.succ (len_vecsOf F Gl)

/-- **every vector has at most a entries coding at most e.** -/
theorem vec_ok (a e : Nat) (STv : List (List (List (List Nat))))
    (hS : forall V, List.Mem V STv -> V.length <= a /\ forall t, List.Mem t V -> (cV (vc tTy t)).length <= e) :
    forall Gl : List (List LibAccLayerC.LG × Nat × Nat × Nat), forall V, List.Mem V (vecsOf (nthG [] STv) Gl) ->
      V.length <= a /\ forall t, List.Mem t V -> (cV (vc tTy t)).length <= e
  | [], _, h => nomatch h
  | (_, k, _, _) :: Gl, V, h => by
    cases h with
    | head =>
      cases nthG_or [] STv k with
      | inl e0 => rw [e0]; exact ⟨Nat.zero_le _, fun t ht => nomatch ht⟩
      | inr hm => exact hS _ hm
    | tail _ h' => exact vec_ok a e STv hS Gl V h'

/-- **every vector codes no longer than the table.** -/
theorem vec_code (STv : List (List (List (List Nat)))) :
    forall Gl : List (List LibAccLayerC.LG × Nat × Nat × Nat), forall V, List.Mem V (vecsOf (nthG [] STv) Gl) ->
      (cV (vc vTy V)).length <= (cV (vc (.list vTy) STv)).length
  | [], _, h => nomatch h
  | (_, k, _, _) :: Gl, V, h => by
    cases h with
    | head =>
      cases nthG_or [] STv k with
      | inl e0 => rw [e0]; exact code_nil_le vTy STv
      | inr hm => exact code_mem vTy hm
    | tail _ h' => exact vec_code STv Gl V h'

section
variable {G : List Ty}

/-- the seed-product term over the layer list with the slot count from the slot list. -/
def pfS (ST : Tm G (.list vTy)) (S : Tm G (.list slTy)) (R kd B Lm : Tm G .nat) (ps : Tm G (.list .nat)) :
    Tm G (.list (.list tTy)) :=
  prodT (vecsT ST (glOfT S R ps kd B (tFS Lm S) (.succ Lm)))

/-- **the value bound of the seed-product term.** -/
theorem vb_pfS (ST : Tm G (.list vTy)) (S : Tm G (.list slTy)) (R kd B Lm : Tm G .nat) (ps : Tm G (.list .nat))
    (r : Env G) (n : Tm G .nat) (fac : Nat -> List (Nat × Nat)) (f : Found.Pnp815.AF)
    (hS : den S r = (toSlots (den n r) (den R r) (den ps r) fac f).map encSl) (c : Nat)
    (hSv : VB c S r) (hR : VB c R r) (hps : VB c ps r) (hkd : VB c kd r) (hB : VB c B r) (hLm : VB c Lm r)
    (hRc : Nat.le (den R r) c) (hkc : Nat.le (den kd r) c) (hbc : Nat.le (den B r) c) (hlc : Nat.le (den Lm r) c)
    (hpc : forall a, List.Mem a (den ps r) -> Nat.le a c)
    (a e s0 W : Nat) (ha : 1 <= a) (hST : VB s0 ST r)
    (hSTa : forall V, List.Mem V (den ST r) -> V.length <= a /\ forall t, List.Mem t V -> (cV (vc tTy t)).length <= e)
    (hWg : Wg c <= W) (hs0 : s0 <= W) (hvW : (c + 1) * (s0 + s0 + 2) + 2 <= W) (hpW : pB a e (c + 1) <= W) :
    VB W (pfS ST S R kd B Lm ps) r := by
  have hG := den_glS n R kd B Lm ps S r fac f hS
  have hGv : VB W (glOfT S R ps kd B (tFS Lm S) (.succ Lm)) r :=
    vb_mono (Wg c) W hWg _ r (vb_glS S R kd B Lm ps r _ hS c hSv hR hps hkd hB hLm _ _ _ _ rfl rfl rfl rfl hRc hkc hbc hlc hpc)
  have hVs := Found.Pnp3310.den_vecsT ST _ r _ hG
  have hlen : (den (vecsT ST (glOfT S R ps kd B (tFS Lm S) (.succ Lm))) r).length <= c + 1 := by
    rw [hVs]
    exact Nat.le_trans (Nat.le_of_eq ((len_vecsOf _ _).trans (len_glOf _ _ _ _ _ _ _))) (Nat.succ_le_succ hlc)
  have hok := vec_ok a e (den ST r) hSTa
  have hcS := vb_res s0 ST r hST
  have hvec : forall V, List.Mem V (den (vecsT ST (glOfT S R ps kd B (tFS Lm S) (.succ Lm))) r) ->
      (cV (vc vTy V)).length <= s0 := fun V hV =>
    Nat.le_trans (vec_code (den ST r) _ V (hVs ▸ hV)) hcS
  have hc : (cV (vc (.list vTy) (den (vecsT ST (glOfT S R ps kd B (tFS Lm S) (.succ Lm))) r))).length <= W :=
    Nat.le_trans (vcL_le (vc vTy) s0 _ (allLe_mem _ _ _ hvec))
      (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) 2) hvW)
  have hVv := Found.Pnp3499.vb_vecsT W ST _ r (vb_mono s0 W hs0 _ r hST) hGv hc
  exact Found.Pnp3498.vb_prodT W _ r hVv (fun l hl => Nat.le_trans
    (prod_code a e (c + 1) ha _ hlen (fun V hV => vec_ok a e (den ST r) hSTa _ V (hVs ▸ hV)) l hl) hpW)

end
end Found.Pnp3501

#print axioms Found.Pnp3501.tl_suf
#print axioms Found.Pnp3501.drop_suf
#print axioms Found.Pnp3501.nthG_or
#print axioms Found.Pnp3501.len_vecsOf
#print axioms Found.Pnp3501.vec_ok
#print axioms Found.Pnp3501.vec_code
#print axioms Found.Pnp3501.vb_pfS
