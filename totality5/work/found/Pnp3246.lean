/-
  T330 piece 3246. found/Pnp3246 -- chain 3, step C3-7 s4 (TLA9f-18s-5): value bounds for the irreducibility test
  irrBT E h p = upToT E (h ++ [1 mod p]) p (pred |h|) (Pnp3128). For p = q + 1, h with entries <= q and |h| + 1 <= N,
  and |E|^|h| <= K, every value of irrBT is bounded (vb_irrBT, from vb_upToT Pnp3245, vb_app and vb_len Pnp3003,
  vb_modT Pnp3159, vb_predT Pnp3242).
    * len_app1, vb_one, vb_irrBT.
  CIC dependence: none.
-/
import found.Pnp3245
namespace Found.Pnp3246
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2986 (predT den_pred)
open Found.Pnp2989 (appT lenT den_app den_len)
open Found.Pnp2999 (cvN_le)
open Found.Pnp3001 (VB)
open Found.Pnp3005 (allB cL codeL allB_mono allB_app)
open Found.Pnp3006 (cP)
open Found.Pnp3007 (cLL)
open Found.Pnp3053 (modT cnt cnt_inv)
open Found.Pnp3055 (den_modC)
open Found.Pnp3128 (irrBT)
open Found.Pnp3159 (le3 vb_modT)
open Found.Pnp3171 (cS)
open Found.Pnp3200 (cPN)
open Found.Pnp3201 (cQQ)
open Found.Pnp3202 (cQL pow_mono)
open Found.Pnp3244 (cSN)
open Found.Pnp3245 (cSU vb_upToT)

variable {G : List Ty}

theorem len_app1 (x : Nat) : forall a : List Nat, (List.append a [x]).length = a.length + 1
  | [] => rfl
  | _ :: a => congrArg Nat.succ (len_app1 x a)

/-- the term 1 mod p is bounded, with value cnt p 1 <= q. -/
theorem vb_one (q M V : Nat) (h8 : 8 <= V) (h3 : 3 * (6 * M + 2) + 2 <= V) (hA1 : Nat.lt (q + 1) M)
    (p : Tm G .nat) (r : Env G) (hpv : VB V p r) (hp : den p r = q + 1) :
    VB V (modT (.succ .zero) p) r /\ Nat.le (den (modT (.succ .zero) p) r) q := by
  have hM : 6 * M + 2 <= V := le3 (6 * M + 2) V h3
  have h1M : 1 <= M := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le q)) (Nat.le_of_lt hA1)
  have hone : VB V (G := G) (.succ .zero) r :=
    ⟨Nat.le_trans (cvN_le 1 M h1M) hM, Nat.le_trans (cvN_le 0 M (Nat.zero_le M)) hM⟩
  refine ⟨vb_modT M V h8 h3 (.succ .zero) p r hone hpv (hp ▸ Nat.zero_lt_succ q) (hp ▸ hA1), ?_⟩
  rw [den_modC, hp]
  exact Nat.le_of_lt_succ (cnt_inv (q + 1) (Nat.zero_lt_succ q) _).1

section
variable (q M N K V : Nat) (h8 : 8 <= V) (h3 : 3 * (6 * M + 2) + 2 <= V)
  (hW : cL M N + cL M N + 2 + (6 * M + 2) <= V) (hP : cP M N <= V) (hS : cS M N <= V) (hSN : cSN M N <= V)
  (hSU : cSU M N <= V) (hAA : q + q * q <= M) (hA2 : q + q <= M) (hA1 : Nat.lt (q + 1) M) (hNV : 6 * N + 2 <= V)
  (hLL : cLL M N K <= V) (hPN : cPN M N K <= V) (hQQ : cQQ M N K <= V) (hQL : cQL M N K <= V)

include h8 h3 hW hP hS hSN hSU hAA hA2 hA1 hNV hLL hPN hQQ hQL in
/-- **the irreducibility test has bounded values.** -/
theorem vb_irrBT (E h : Tm G (.list .nat)) (p : Tm G .nat) (r : Env G)
    (vE : VB V E r) (vh : VB V h r) (vp : VB V p r) (hp : den p r = q + 1)
    (hE : allB q (den E r)) (hE1 : 1 <= (den E r).length) (hEn : (den E r).length <= N)
    (hh : allB q (den h r)) (hhn : (den h r).length + 1 <= N) (hK : Nat.le (Nat.pow (den E r).length (den h r).length) K) :
    VB V (irrBT E h p) r := by
  have hqM : q <= M := Nat.le_trans (Nat.le_succ q) (Nat.le_of_lt hA1)
  have hcL : cL M N <= V := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (Nat.le_add_right _ _) hW))
  have h6 : 6 * (den h r).length + 2 <= V :=
    Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Nat.le_trans (Nat.le_succ _) hhn)) 2) hNV
  have ⟨vo, ho⟩ := vb_one q M V h8 h3 hA1 p r vp hp
  have hc : allB q [den (modT (.succ .zero) p) r] := ⟨ho, True.intro⟩
  have hgB : allB q (List.append (den h r) [den (modT (.succ .zero) p) r]) := allB_app q _ _ hh hc
  have hgn : (List.append (den h r) [den (modT (.succ .zero) p) r]).length <= N :=
    Nat.le_trans (Nat.le_of_eq (len_app1 _ _)) hhn
  have vc1 : VB V (G := G) (.cons (modT (.succ .zero) p) .nil) r :=
    ⟨Nat.le_trans (codeL M N _ (allB_mono q M hqM _ hc) (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 0))
      (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hhn))) hcL, vo,
      Nat.le_trans (codeL M N [] True.intro (Nat.zero_le N)) hcL⟩
  have vg : VB V (appT h (.cons (modT (.succ .zero) p) .nil)) r :=
    Found.Pnp3003.vb_app (W := V) h _ r vh vc1 (Nat.le_trans (codeL M N _ (allB_mono q M hqM _ hgB) hgn) hcL)
  have vn : VB V (predT (lenT h)) r :=
    Found.Pnp3242.vb_predT V (lenT h) r (Found.Pnp3003.vb_len (W := V) h r vh h6)
      (Nat.le_trans (Nat.le_of_eq (congrArg (fun x => Nat.add (Nat.mul 6 x) 2) (den_len h r))) h6)
  have hdn : den (predT (lenT h)) r = Nat.pred (den h r).length := by rw [den_pred, den_len]
  have hga : den (appT h (.cons (modT (.succ .zero) p) .nil)) r = List.append (den h r) [den (modT (.succ .zero) p) r] := den_app _ _ _
  exact vb_upToT q M N K V h8 h3 hW hP hS hSN hSU hAA hA2 hA1 hNV hLL hPN hQQ hQL E _ p _ r vE vg vp vn hp hE hE1 hEn
    (hga ▸ hgB) (hga ▸ hgn)
    (Nat.le_trans (Nat.le_of_eq (congrArg Nat.succ hdn)) (Nat.le_trans (Nat.succ_le_succ (Found.Pnp3242.pred_le _)) hhn))
    (Nat.le_trans (Nat.le_of_eq (congrArg (Nat.pow (den E r).length) hdn))
      (Nat.le_trans (pow_mono (den E r).length _ hE1 _ (Found.Pnp3242.pred_le _)) hK))
end

end Found.Pnp3246

#print axioms Found.Pnp3246.len_app1
#print axioms Found.Pnp3246.vb_one
#print axioms Found.Pnp3246.vb_irrBT
