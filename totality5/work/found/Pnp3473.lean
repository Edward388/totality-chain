/-
  T330 piece 3473. found/Pnp3473 -- chain 3, step 18t-11h-20x(c5d-5d-4): the slot compiler as one register program.
  The context GT holds the variable count n, the round count R, the period list and the formula code bits. On inputs z
  that are environment codes of GT with a formula f coded by bits, satisfying the formula conditions QA (Pnp3398) and
  the slot hypotheses, and with the fan-in, certificate length, depth, size, modulus bound, period bound, gate bound and
  token length of f at most |z| (RT), every parameter of vb_toSlotsU (Pnp3470) is at most s = |z| + Ct, where Ct
  covers the code of the constant certificate table. So the slot-list term is bounded by Wsl (|z| + Ct), the value of
  the polynomial WslP composed with x + Ct (Pnp3472), and cf_of_VB (Pnp3047) makes it one register program
  (cf_toSlots).
    * GT, Ct, RT, bnd_nat, bnd_len, cf_toSlots.
  CIC dependence: none.
-/
import found.Pnp3472
import found.Pnp3215
namespace Found.Pnp3473
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3 (PE pe)
open Found.Owf219 (CompF cf_id)
open Found.Pnp3001 (VB)
open Found.Pnp3023 (tkA)
open Found.Pnp3047 (cf_of_VB)
open Found.Pnp3212 (var_le vb_var)
open Found.Pnp3214 (decE decE_ok nat_le_code len_le_vc)
open Found.Pnp3304 (slTy)
open Found.Pnp3338 (litL facL toSlotsT)
open Found.Pnp3398 (QA)
open Found.Pnp3470 (Wsl)
open Found.Pnp3472 (WslP pe_Wsl)
open Found.Pnp815 (AF)
open Found.Pnp821 (encA)
open LibAccPrimeList (ModsOK)

/-- the context: variable count, round count, period list, formula code. -/
def GT : List Ty := [.nat, .nat, .list .nat, .list .bool]

section
variable (fac : Nat -> List (Nat × Nat)) (Mt : Nat)

/-- the constant: the code length of the certificate table, plus 6. -/
def Ct : Nat := (cV (vc (.list (.list (.prod .nat .nat))) (facL fac 0 (Mt + 1)))).length + 6

/-- the inputs of the slot compiler. -/
def RT (z : List Bool) : Prop :=
  Exists fun r : Env GT => Exists fun f : AF => Exists fun K : Nat => Exists fun A : Nat => Exists fun Z : Nat =>
  Exists fun G1 : Nat => Exists fun D : Nat => Exists fun Mx : Nat => Exists fun P1 : Nat =>
    z = cV (envCode r) /\ QA (litL (G := GT) (facL fac 0 (Mt + 1))) r fac (r.get .z) G1 K A D Z f /\ 3 <= G1 /\
    ModsOK (fun m => m <= Mx) f /\ ModsOK (fun m => m <= Mt) f /\
    (forall y : Nat, List.Mem y (r.get (.s (.s .z))) -> y <= P1) /\ r.get (.s (.s (.s .z))) = encA f [] /\
    K <= z.length /\ A <= z.length /\ D <= z.length /\ Z <= z.length /\ Mx <= z.length /\ P1 <= z.length /\
    G1 <= z.length /\ (tkA f []).length <= z.length
end

theorem bnd_nat (r : Env GT) (v : Var GT .nat) : Nat.le (r.get v) (cV (envCode r)).length :=
  Nat.le_trans (nat_le_code _) (var_le r v)

theorem bnd_len {t : Ty} (r : Env GT) (v : Var GT (.list t)) : (r.get v).length <= (cV (envCode r)).length :=
  Nat.le_trans (len_le_vc _ _) (var_le r v)

/-- **the slot compiler is one register program on RT.** -/
theorem cf_toSlots (fac : Nat -> List (Nat × Nat)) (Mt : Nat) (hfac0 : fac 0 = []) :
    CompF (RT fac Mt) (fun z => cV (vc (.list slTy)
      (den (toSlotsT (G := GT) (.var .z) (.var (.s .z)) (.var (.s (.s .z))) fac Mt (.var (.s (.s (.s .z))))) (decE GT z)))) := by
  refine cf_of_VB _ (RT fac Mt) (fun z => z) (decE GT) (Found.Pnp3.comp WslP (.add .x (.c (Ct fac Mt)))) .x
    (cf_id (RT fac Mt)) ?_ ?_ ?_
  · intro z hz
    have ⟨r, _, _, _, _, _, _, _, _, ez, _⟩ := hz
    subst ez
    rw [decE_ok]
  · intro z hz
    have ⟨r, f, K, A, Z, G1, D, Mx, P1, ez, hq, hG, hmx, hmt, hP1, hb, hK, hA, hD, hZ, hMx, hP1s, hG1, htk⟩ := hz
    subst ez
    rw [decE_ok, Found.Pnp3.pe_comp]
    show VB (pe WslP ((cV (envCode r)).length + Ct fac Mt)) _ r
    rw [pe_Wsl]
    have hz6 : (cV (envCode r)).length <= (cV (envCode r)).length + Ct fac Mt := Nat.le_add_right _ _
    have hs6 : 6 <= (cV (envCode r)).length + Ct fac Mt := Nat.le_trans (Nat.le_add_left 6 _) (Nat.le_add_left _ _)
    have up : forall a : Nat, a <= (cV (envCode r)).length -> a <= (cV (envCode r)).length + Ct fac Mt :=
      fun a h => Nat.le_trans h hz6
    have henc : (encA f []).length <= (cV (envCode r)).length := hb ▸ bnd_len r (.s (.s (.s .z)))
    have htc : (cV (vc (.list (.list (.prod .nat .nat))) (facL fac 0 (Mt + 1)))).length <= (cV (envCode r)).length + Ct fac Mt :=
      Nat.le_trans (Nat.le_add_right _ 6) (Nat.le_add_left _ _)
    exact Found.Pnp3470.vb_toSlotsU r fac Mt (r.get .z) K A Z (.var (.s .z)) (.var (.s (.s .z))) f G1 D hq hG Mx hmx hmt
      P1 hP1 hfac0 (.var (.s (.s (.s .z)))) hb (.var .z) rfl (r.get (.s .z)) rfl (r.get (.s (.s .z))) rfl
      _ hs6 (up _ (bnd_nat r .z)) (up _ hK) (up _ hA) (up _ hD) (up _ hZ) (up _ hMx) (up _ (bnd_nat r (.s .z)))
      (up _ (bnd_len r (.s (.s .z)))) (up _ hP1s) (up _ hG1) (up _ htk) (up _ henc) htc
      (vb_var _ r _ hz6) (vb_var _ r _ hz6) (vb_var _ r _ hz6) (vb_var _ r _ hz6)
  · intro z hz
    have ⟨r, _, _, _, _, _, _, _, _, ez, _⟩ := hz
    subst ez
    rw [decE_ok]
    exact Nat.le_refl _

end Found.Pnp3473

#print axioms Found.Pnp3473.bnd_nat
#print axioms Found.Pnp3473.bnd_len
#print axioms Found.Pnp3473.cf_toSlots
