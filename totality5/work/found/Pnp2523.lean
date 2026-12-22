/-
  T330 piece 2523. found/Pnp2523 -- the (alpha, beta) family of the gap-MCSP form of H67 and its weakest members
  (chain 6-7, item 2: weakest forms).
  Oliveira-Santhanam 2018 Thm 20(ii) (original checked) is stated for (alpha, beta)-MCSP[n^k], 1/2 < beta < alpha <= 1;
  Pnp2514 took alpha = 1. yesA k an ad: some NAND circuit with at most n^k gates agrees with T on at least
  (an/ad) |T| positions. Promise problems order by inclusion: a solver of a larger promise solves a smaller one, so a
  lower bound for the smaller promise gives one for the larger (nnlp_mono). NO sets grow with beta (noG_mono), YES
  sets shrink as alpha grows (yesA_mono), and yesG is yesA with alpha = 1 (yes_yesA). Hence:
    * the lower-bound half NoNearLinP passes from beta to every beta' >= beta and from alpha to every alpha' <= alpha
      (nnl_beta, nnl_alpha): the strongest lower-bound target is small beta with large alpha;
    * the magnification half passes the other way (mag_beta, mag_alpha): the weakest magnification hypothesis is
      large beta with small alpha; MagOSA at alpha = 1 gives MagOS of Pnp2514 (magOS_of_A).
    * beqB_refl, agree_self, yesA, yes_yesA, yesA_mono, lt_mul, lt_cancel, noG_mono, nnlp_mono, nnl_beta, nnl_alpha,
      MagOSA, mag_beta, mag_alpha, magOS_of_A.
  CIC dependence: none.
-/
import found.Pnp2514
import found.Pnp101
import lib.Semi
namespace Found.Pnp2523
set_option autoImplicit false
open Found.Pnp2329 (S7)
open Found.Pnp2507 (lg)
open Found.Pnp2512 (NG WFC tabN beqB)
open Found.Pnp2514 (agreeN yesG noG SizeInP NoNearLinP MagOS)

theorem beqB_refl : forall a : Bool, beqB a a = true
  | false => rfl
  | true => rfl

theorem agree_self : forall T : List Bool, agreeN T T = T.length
  | [] => rfl
  | a :: T => by
    show cond (beqB a a) 1 0 + agreeN T T = T.length + 1
    rw [beqB_refl, agree_self T]
    exact Nat.add_comm 1 _

/-- YES instances with alpha = an/ad: some NAND circuit with at most n^k gates agrees with T on at least
    (an/ad) |T| positions. -/
def yesA (k an ad : Nat) (T : List Bool) : Prop :=
  T.length = 2 ^ lg T.length /\ Exists fun C : List NG => Exists fun o : Nat =>
    C.length <= lg T.length ^ k /\ WFC (lg T.length) 0 C /\ o < lg T.length + C.length /\
    an * T.length <= agreeN (tabN (lg T.length) C o) T * ad

theorem yes_yesA (k a : Nat) (T : List Bool) (h : yesG k T) : yesA k a a T := by
  have ⟨hl, C, o, h1, h2, h3, h4⟩ := h
  refine ⟨hl, C, o, h1, h2, h3, ?_⟩
  rw [h4, agree_self]
  exact Nat.le_of_eq (Nat.mul_comm _ _)

/-- A larger alpha (an'/ad' >= an/ad) gives fewer YES instances. -/
theorem yesA_mono (k an ad an' ad' : Nat) (hd' : 1 <= ad') (hr : an * ad' <= an' * ad) (T : List Bool)
    (h : yesA k an' ad' T) : yesA k an ad T := by
  have ⟨hl, C, o, h1, h2, h3, h4⟩ := h
  refine ⟨hl, C, o, h1, h2, h3, ?_⟩
  generalize agreeN (tabN (lg T.length) C o) T = A at h4 ⊢
  generalize T.length = L at h4 ⊢
  have e1 : an * L * ad' = L * (an * ad') := by lib_nat
  have e2 : L * (an' * ad) = an' * L * ad := by lib_nat
  have e3 : A * ad' * ad = A * ad * ad' := by lib_nat
  have s1 : an * L * ad' <= an' * L * ad := by
    rw [e1, ← e2]; exact Nat.mul_le_mul_left L hr
  have s2 : an' * L * ad <= A * ad * ad' := by
    rw [← e3]; exact Nat.mul_le_mul_right ad h4
  exact Found.Pnp101.cancel_r hd' (Nat.le_trans s1 s2)

theorem lt_mul (x y c : Nat) (h : x < y) (hc : 1 <= c) : x * c < y * c := by
  have t : (x + 1) * c <= y * c := Nat.mul_le_mul_right c h
  rw [Nat.succ_mul] at t
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hc) t

theorem lt_cancel (x y c : Nat) (h : x * c < y * c) : x < y := by
  cases Nat.lt_or_ge x y with
  | inl r => exact r
  | inr r => exact absurd (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_right c r)) (Nat.lt_irrefl _)

/-- A larger beta (bn'/bd' >= bn/bd) gives more NO instances. -/
theorem noG_mono (k bn bd bn' bd' : Nat) (hd' : 1 <= bd') (hr : bn * bd' <= bn' * bd) (T : List Bool)
    (h : noG k bn bd T) : noG k bn' bd' T := by
  refine ⟨h.1, fun C o h1 h2 h3 => ?_⟩
  have h4 := h.2 C o h1 h2 h3
  generalize agreeN (tabN (lg T.length) C o) T = A at h4 ⊢
  generalize T.length = L at h4 ⊢
  apply lt_cancel _ _ bd
  have e1 : A * bd' * bd = A * bd * bd' := by lib_nat
  have e2 : bn * L * bd' = L * (bn * bd') := by lib_nat
  have e3 : L * (bn' * bd) = bn' * L * bd := by lib_nat
  rw [e1]
  apply Nat.lt_of_lt_of_le (lt_mul _ _ bd' h4 hd')
  rw [e2, ← e3]
  exact Nat.mul_le_mul_left L hr

/-- A lower bound for a smaller promise gives one for a larger promise. -/
theorem nnlp_mono (Y No Y' No' : List Bool -> Prop) (hY : forall x, Y x -> Y' x) (hN : forall x, No x -> No' x)
    (h : NoNearLinP Y No) : NoNearLinP Y' No' := fun c hs =>
  h c (fun N => match hs N with
    | ⟨C, o, hsz, hv⟩ => ⟨C, o, hsz, fun x hx =>
        ⟨fun hy => (hv x hx).1 (hY x hy), fun hn => (hv x hx).2 (hN x hn)⟩⟩)

theorem nnl_beta (k an ad bn bd bn' bd' : Nat) (hd' : 1 <= bd') (hr : bn * bd' <= bn' * bd)
    (h : NoNearLinP (yesA k an ad) (noG k bn bd)) : NoNearLinP (yesA k an ad) (noG k bn' bd') :=
  nnlp_mono _ _ _ _ (fun _ y => y) (fun T t => noG_mono k bn bd bn' bd' hd' hr T t) h

theorem nnl_alpha (k an ad an' ad' bn bd : Nat) (hd' : 1 <= ad') (hr : an * ad' <= an' * ad)
    (h : NoNearLinP (yesA k an' ad') (noG k bn bd)) : NoNearLinP (yesA k an ad) (noG k bn bd) :=
  nnlp_mono _ _ _ _ (fun T y => yesA_mono k an ad an' ad' hd' hr T y) (fun _ n => n) h

/-- The magnification implication for (an/ad, bn/bd)-MCSP[n^k]. -/
def MagOSA (k an ad bn bd : Nat) : Prop := NoNearLinP (yesA k an ad) (noG k bn bd) -> S7

/-- A magnification statement at beta passes to every smaller beta. -/
theorem mag_beta (k an ad bn bd bn' bd' : Nat) (hd' : 1 <= bd') (hr : bn * bd' <= bn' * bd)
    (h : MagOSA k an ad bn' bd') : MagOSA k an ad bn bd := fun hl =>
  h (nnlp_mono _ _ _ _ (fun _ y => y) (fun T t => noG_mono k bn bd bn' bd' hd' hr T t) hl)

/-- A magnification statement at alpha passes to every larger alpha. -/
theorem mag_alpha (k an ad an' ad' bn bd : Nat) (hd' : 1 <= ad') (hr : an * ad' <= an' * ad)
    (h : MagOSA k an ad bn bd) : MagOSA k an' ad' bn bd := fun hl =>
  h (nnlp_mono _ _ _ _ (fun T y => yesA_mono k an ad an' ad' hd' hr T y) (fun _ n => n) hl)

/-- MagOSA at alpha = 1 gives MagOS of Pnp2514. -/
theorem magOS_of_A (k a bn bd : Nat) (h : MagOSA k a a bn bd) : MagOS k bn bd := fun hl =>
  h (nnlp_mono _ _ _ _ (fun T y => yes_yesA k a T y) (fun _ n => n) hl)

end Found.Pnp2523

#print axioms Found.Pnp2523.beqB_refl
#print axioms Found.Pnp2523.agree_self
#print axioms Found.Pnp2523.yes_yesA
#print axioms Found.Pnp2523.yesA_mono
#print axioms Found.Pnp2523.lt_mul
#print axioms Found.Pnp2523.lt_cancel
#print axioms Found.Pnp2523.noG_mono
#print axioms Found.Pnp2523.nnlp_mono
#print axioms Found.Pnp2523.nnl_beta
#print axioms Found.Pnp2523.nnl_alpha
#print axioms Found.Pnp2523.mag_beta
#print axioms Found.Pnp2523.mag_alpha
#print axioms Found.Pnp2523.magOS_of_A
