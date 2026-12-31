/-
  T330 generated piece Sl3456 (gen_seedless.py from found/Pnp3456, seedless count of Pnp3613/Pnp3614). found/Sl3456 -- chain 3, step 18t-11h-20x(c5d-4c): the value bound of the variable slots.
  The variable slots varSlotsT nt build the list of nt pass slots by appending the constant slot c0T at each round.
  Every round value is a prefix of the final one, so its code is at most the final code (acc_mono). The constant slot
  has value bound V as soon as its code is at most V (vb_c0). Hence varSlotsT nt has value bound V when nt has value
  bound V and the final list code is at most V (vb_varSlotsT).
    * c0T, accV, acc_step, acc_mono, vb_c0, vb_varSlotsT.
  CIC dependence: none.
-/
import found.Sl3455
import found.Pnp3454
import found.Pnp3405
import found.Pnp3003
import found.Pnp3614
namespace Found.Sl3456
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2989 (appT den_app)
open Found.Pnp3001 (VB)
open Found.Pnp3046 (numT)
open Found.Pnp3304 (slTy lgTy gkTy)
open Found.Pnp3338 (varSlotsT)

variable {G : List Ty}

/-- the constant pass slot appended at every round. -/
def c0T {H : List Ty} : Tm H (.list slTy) := .cons (.pair .zero (.pair (.pair (numT 2) (.pair .zero .zero)) .nil)) .nil

/-- the value after j rounds. -/
def accV (r : Env G) (j : Nat) : Ty.D (.list slTy) :=
  nrec ([] : Ty.D (.list slTy)) (fun i acc => den (appT (G := .list slTy :: .nat :: G) (.var .z) c0T) (Env.cons acc (Env.cons i r))) j

theorem acc_step (r : Env G) (j : Nat) : (cV (vc (.list slTy) (accV r j))).length <= (cV (vc (.list slTy) (accV r (j + 1)))).length := by
  show (cV (vc (.list slTy) (accV r j))).length <=
    (cV (vc (.list slTy) (den (appT (G := .list slTy :: .nat :: G) (.var .z) c0T) (Env.cons (t := .list slTy) (accV r j) (Env.cons (t := .nat) j r))))).length
  rw [den_app]
  exact Found.Pnp3155.code_app_l slTy _ (accV r j)

/-- **every round value is within the final code.** -/
theorem acc_mono (r : Env G) (j k : Nat) (h : j <= k) : (cV (vc (.list slTy) (accV r j))).length <= (cV (vc (.list slTy) (accV r k))).length := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (acc_step r _)

/-- **the constant slot is within V when its code is.** -/
theorem vb_c0 {H : List Ty} (V : Nat) (e : Env H) (h : (cV (vc (.list slTy) (den (c0T (H := H)) e))).length <= V) : VB V (c0T (H := H)) e := by
  have hs : (cV (vc slTy ((0 : Nat), (((2 : Nat), ((0 : Nat), (0 : Nat))), ([] : List (Prod Nat Bool)))))).length <= V :=
    Nat.le_trans (Found.Pnp3445.code_head slTy _ []) h
  have hr := Nat.le_trans (Found.Pnp3404.cr (a := .nat) (b := lgTy) ((0 : Nat), (((2 : Nat), ((0 : Nat), (0 : Nat))), ([] : List (Prod Nat Bool))))) hs
  have hg := Nat.le_trans (Found.Pnp3404.cl (a := gkTy) (b := .list (.prod .nat .bool)) (((2 : Nat), ((0 : Nat), (0 : Nat))), ([] : List (Prod Nat Bool)))) hr
  have hw := Nat.le_trans (Found.Pnp3404.cr (a := gkTy) (b := .list (.prod .nat .bool)) (((2 : Nat), ((0 : Nat), (0 : Nat))), ([] : List (Prod Nat Bool)))) hr
  have h2 := Nat.le_trans (Found.Pnp3404.cl (a := .nat) (b := .prod .nat .nat) ((2 : Nat), ((0 : Nat), (0 : Nat)))) hg
  have h00 := Nat.le_trans (Found.Pnp3404.cr (a := .nat) (b := .prod .nat .nat) ((2 : Nat), ((0 : Nat), (0 : Nat)))) hg
  have hz := Nat.le_trans (Found.Pnp3404.cl (a := .nat) (b := .nat) ((0 : Nat), (0 : Nat))) h00
  have hn := Nat.le_trans (Found.Pnp3154.code_tail slTy ((0 : Nat), (((2 : Nat), ((0 : Nat), (0 : Nat))), ([] : List (Prod Nat Bool)))) []) h
  have h14 : 6 * 2 + 2 <= V := by
    rw [← Found.Pnp2999.cvN_len 2]
    exact h2
  exact ⟨h, ⟨hs, Nat.le_trans (Found.Pnp3404.cl (a := .nat) (b := lgTy) ((0 : Nat), (((2 : Nat), ((0 : Nat), (0 : Nat))), ([] : List (Prod Nat Bool))))) hs,
    ⟨hr, ⟨hg, Found.Pnp3405.vb_numT V e 2 h14, ⟨h00, hz, hz⟩⟩, hw⟩⟩, hn⟩

/-- **the value bound of the variable slots.** -/
theorem vb_varSlotsT (V : Nat) (nt : Tm G .nat) (r : Env G) (hnt : VB V nt r)
    (hV : (cV (vc (.list slTy) (den (varSlotsT nt) r))).length <= V) : VB V (varSlotsT nt) r := by
  have hfin : (cV (vc (.list slTy) (accV r (den nt r)))).length <= V := hV
  refine ⟨hV, hnt, Nat.le_trans (Found.Pnp3155.code_nil_le slTy _) hfin, fun j hj => ?_⟩
  have ha : (cV (vc (.list slTy) (accV r j))).length <= V := Nat.le_trans (acc_mono r j _ (Nat.le_of_lt hj)) hfin
  have h1 : (cV (vc (.list slTy) (accV r (j + 1)))).length <= V := Nat.le_trans (acc_mono r (j + 1) _ hj) hfin
  have happ : (cV (vc (.list slTy) (List.append (accV r j) (den (c0T (H := .list slTy :: .nat :: G)) (Env.cons (t := .list slTy) (accV r j) (Env.cons (t := .nat) j r)))))).length <= V := by
    have e1 : accV r (j + 1) = List.append (accV r j) (den (c0T (H := .list slTy :: .nat :: G)) (Env.cons (t := .list slTy) (accV r j) (Env.cons (t := .nat) j r))) :=
      den_app (.var .z) c0T (Env.cons (t := .list slTy) (accV r j) (Env.cons (t := .nat) j r))
    rw [← e1]
    exact h1
  have hc : (cV (vc (.list slTy) (den (c0T (H := .list slTy :: .nat :: G)) (Env.cons (t := .list slTy) (accV r j) (Env.cons (t := .nat) j r))))).length <= V :=
    Nat.le_trans (Found.Pnp3154.code_app_r slTy _ _) happ
  exact Found.Pnp3003.vb_app V (.var .z) c0T _ ha (vb_c0 V _ hc) happ

end Found.Sl3456

#print axioms Found.Sl3456.acc_step
#print axioms Found.Sl3456.acc_mono
#print axioms Found.Sl3456.vb_c0
#print axioms Found.Sl3456.vb_varSlotsT
