/-
  T330 piece 3398. found/Pnp3398 -- chain 3, step 18t-11h-20v: a code bound for every part value of the compiler fold.
  The code of a fold value encC S W d is bounded by the bounds of its slot code, its wire code and its depth (code_encC).
  Fix caps n (variables), G and K (certificate and fan-in), A (certificate length), D (depth) and Z (size). The
  properties QA (VarsOK, fanA <= K, certificates bounded, certificate lengths <= A, the table holds the certificates,
  dpA <= D, szA <= Z) and QL (the list forms, with lenL <= K) pass to the parts (down_Q). The value of a formula or list
  with QA or QL has code length at most CB (val_A, val_L): its slots have time at most (R + 1) D + |ps| + 1, are at most
  Z (A + 1) many, and their wires point below Z (A + 1) + n. So by sub_B of Pnp3397 every part value of a formula with
  QA, in particular every entry of every stack met by the token run (acc_sub of Pnp3394), has code length at most CB
  (part_code).
    * code_encC, QA, QL, gate_down, down_Q, CB, slots_cap, wires_cap, val_A, val_L, part_code.
  CIC dependence: none.
-/
import found.Pnp3388
import found.Pnp3394
import found.Pnp3397
namespace Found.Pnp3398
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp815 (AF AFL dpA dpL szA szL)
open Found.Pnp3023 (semA semL)
open Found.Pnp3025 (alOf)
open Found.Pnp3310 (nthG)
open Found.Pnp3332 (WR SR compRF compRL)
open Found.Pnp3334 (wrTy srTy encSR)
open Found.Pnp3336 (crTy encC crOps)
open Found.Pnp3383 (sB wB)
open Found.Pnp3388 (CertB)
open Found.Pnp3393 (SubA)
open Found.Pnp3397 (Down)
open LibAccToLC (VarsOK VarsOKL)
open LibAccPrimeList (ModsOK ModsOKL)
open LibAccToLCShape (lenL fanA fanL)

/-- the code of a fold value from the codes of its parts. -/
theorem code_encC (S : List SR) (W : List WR) (d SL WL D : Nat)
    (hS : (cV (vcL (vc srTy) (S.map encSR))).length <= SL) (hW : (cV (vcL (vc wrTy) W)).length <= WL) (hd : d <= D) :
    (cV (vc crTy (encC S W d))).length <= SL + SL + 2 + (WL + WL + 2 + (6 * D + 2)) := by
  show (enc (cV (vcL (vc srTy) (LibAccFqRounds.mapL encSR S))) (enc (cV (vcL (vc wrTy) W)) (cV (vcN d)))).length <= _
  rw [Found.Pnp3334.mapL_lm]
  exact Found.Pnp3383.enc_le _ _ _ _ hS (Found.Pnp3383.enc_le _ _ _ _ hW (Found.Pnp2999.cvN_le d D hd))

section
variable {G0 : List Ty} (tab : Tm G0 (.list (.list (.prod .nat .nat)))) (r : Env G0) (fac : Nat -> List (Nat × Nat))
  (n G K A D Z : Nat)

/-- the formula property. -/
def QA (f : AF) : Prop :=
  VarsOK n f /\ fanA f <= K /\ ModsOK (CertB fac G K) f /\ ModsOK (fun m => (fac m).length <= A) f /\
  ModsOK (fun m => nthG [] (den tab r) m = fac m) f /\ dpA f <= D /\ szA f <= Z

/-- the list property. -/
def QL (l : AFL) : Prop :=
  VarsOKL n l /\ lenL l <= K /\ fanL l <= K /\ ModsOKL (CertB fac G K) l /\ ModsOKL (fun m => (fac m).length <= A) l /\
  ModsOKL (fun m => nthG [] (den tab r) m = fac m) l /\ dpL l <= D /\ szL l <= Z

theorem gate_down (l : AFL) (h : VarsOKL n l /\ Nat.max (lenL l) (fanL l) <= K /\ ModsOKL (CertB fac G K) l /\
    ModsOKL (fun m => (fac m).length <= A) l /\ ModsOKL (fun m => nthG [] (den tab r) m = fac m) l /\ dpL l + 1 <= D /\
    szL l + 1 <= Z) : QL tab r fac n G K A D Z l :=
  ⟨h.1, Nat.le_trans (LibAccToLC.max_le_l _ _) h.2.1, Nat.le_trans (LibAccToLC.max_le_r _ _) h.2.1, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.1, Nat.le_trans (Nat.le_succ _) h.2.2.2.2.2.1, Nat.le_trans (Nat.le_succ _) h.2.2.2.2.2.2⟩

/-- **the properties pass to the parts.** -/
theorem down_Q : Down (QA tab r fac n G K A D Z) (QL tab r fac n G K A D Z) where
  neg := fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, Nat.le_trans (Nat.le_succ _) h.2.2.2.2.2.2⟩
  andG := fun l h => gate_down tab r fac n G K A D Z l h
  orG := fun l h => gate_down tab r fac n G K A D Z l h
  modG := fun _ l h => gate_down tab r fac n G K A D Z l
    ⟨h.1, h.2.1, h.2.2.1.2, h.2.2.2.1.2, h.2.2.2.2.1.2, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  consA := fun _ _ h => ⟨h.1.1, Nat.le_trans (LibAccToLC.max_le_l _ _) h.2.2.1, h.2.2.2.1.1, h.2.2.2.2.1.1,
    h.2.2.2.2.2.1.1, Nat.le_trans (LibAccToLC.max_le_l _ _) h.2.2.2.2.2.2.1,
    Nat.le_trans (Nat.le_add_right _ _) h.2.2.2.2.2.2.2⟩
  consL := fun _ _ h => ⟨h.1.2, Nat.le_trans (Nat.le_succ _) h.2.1, Nat.le_trans (LibAccToLC.max_le_r _ _) h.2.2.1,
    h.2.2.2.1.2, h.2.2.2.2.1.2, h.2.2.2.2.2.1.2, Nat.le_trans (LibAccToLC.max_le_r _ _) h.2.2.2.2.2.2.1,
    Nat.le_trans (Nat.le_add_left _ _) h.2.2.2.2.2.2.2⟩

/-- the code bound of a part value. -/
def CB (R : Nat) (ps : List Nat) : Nat :=
  (Z * (A + 1) * (2 * sB ((R + 1) * D + ps.length + 1) G (Z * (A + 1) + n) K + 2) + 2) +
  (Z * (A + 1) * (2 * sB ((R + 1) * D + ps.length + 1) G (Z * (A + 1) + n) K + 2) + 2) + 2 +
  (((K + 1) * (2 * wB (Z * (A + 1) + n) + 2) + 2) + ((K + 1) * (2 * wB (Z * (A + 1) + n) + 2) + 2) + 2 + (6 * D + 2))

theorem slots_cap (R : Nat) (ps : List Nat) (hG : 3 <= G) (S : List SR) (d len : Nat) (hd : d <= D) (hl : S.length <= len)
    (hlZ : len <= Z * (A + 1)) (hQ : Found.Pnp3388.allQ ((R + 1) * d + ps.length + 1) G K S)
    (hW : Found.Pnp3380.allS n len S) :
    (cV (vcL (vc srTy) (S.map encSR))).length <=
      Z * (A + 1) * (2 * sB ((R + 1) * D + ps.length + 1) G (Z * (A + 1) + n) K + 2) + 2 := by
  have hQ' := Found.Pnp3388.allQ_mono _ _ G K (Found.Pnp3388.tm_le R ps d D hd) S hQ
  exact Found.Pnp3383.slots_le _ G _ K _ hG S (fun s hm =>
    ⟨(Found.Pnp3388.allQ_mem _ G K _ hQ' s hm).1, (Found.Pnp3388.allQ_mem _ G K _ hQ' s hm).2.1,
     fun w hw => Nat.le_trans (Found.Pnp3388.allS_mem n _ _ hW s hm w hw) (Nat.add_le_add_right hlZ n),
     (Found.Pnp3388.allQ_mem _ G K _ hQ' s hm).2.2⟩) (Nat.le_trans hl hlZ)

theorem wires_cap (W : List WR) (len : Nat) (hlZ : len <= Z * (A + 1)) (hk : W.length <= K + 1)
    (hW : Found.Pnp3380.allW n len W) :
    (cV (vcL (vc wrTy) W)).length <= (K + 1) * (2 * wB (Z * (A + 1) + n) + 2) + 2 :=
  Found.Pnp3383.wires_le _ _ W (fun w hw => Nat.le_trans (Found.Pnp3388.allW_mem n len W hW w hw)
    (Nat.add_le_add_right hlZ n)) hk

/-- **the value of a formula with QA has code at most CB.** -/
theorem val_A (R : Tm G0 .nat) (psL : Tm G0 (.list .nat)) (hG : 3 <= G) (f : AF) (hf : QA tab r fac n G K A D Z f) :
    (cV (vc crTy (semA (alOf (crOps R psL tab) r) f))).length <= CB n G K A D Z (den R r) (den psL r) := by
  rw [Found.Pnp3336.sem_crA R psL tab r fac f hf.2.2.2.2.1]
  have hl := Found.Pnp3378.len_compRF (den R r) (den psL r) fac A f hf.2.2.2.1
  have hlZ : szA f * (A + 1) <= Z * (A + 1) := Nat.mul_le_mul_right (A + 1) hf.2.2.2.2.2.2
  exact code_encC _ _ _ _ _ D
    (slots_cap n G K A D Z (den R r) (den psL r) hG _ (dpA f) (szA f * (A + 1)) hf.2.2.2.2.2.1 hl hlZ
      (Found.Pnp3388.slotsQ (den R r) (den psL r) fac G K f hf.2.1 hf.2.2.1)
      (Found.Pnp3380.allS_mono n _ _ hl _ (Found.Pnp3380.slots_wires (den R r) (den psL r) fac n f hf.1)))
    (wires_cap n K A Z _ _ hlZ (Nat.le_add_left 1 K)
      (Found.Pnp3380.allW_mono n _ _ hl _ ⟨Found.Pnp3380.wire_out (den R r) (den psL r) fac n f hf.1, True.intro⟩))
    hf.2.2.2.2.2.1

/-- **the value of a list with QL has code at most CB.** -/
theorem val_L (R : Tm G0 .nat) (psL : Tm G0 (.list .nat)) (hG : 3 <= G) (l : AFL) (hf : QL tab r fac n G K A D Z l) :
    (cV (vc crTy (semL (alOf (crOps R psL tab) r) l))).length <= CB n G K A D Z (den R r) (den psL r) := by
  rw [Found.Pnp3336.sem_crL R psL tab r fac l hf.2.2.2.2.2.1]
  have hl := Found.Pnp3378.len_compRL (den R r) (den psL r) fac A l hf.2.2.2.2.1
  have hlZ : szL l * (A + 1) <= Z * (A + 1) := Nat.mul_le_mul_right (A + 1) hf.2.2.2.2.2.2.2
  exact code_encC _ _ _ _ _ D
    (slots_cap n G K A D Z (den R r) (den psL r) hG _ (dpL l) (szL l * (A + 1)) hf.2.2.2.2.2.2.1 hl hlZ
      (Found.Pnp3388.slotsQL (den R r) (den psL r) fac G K l hf.2.2.1 hf.2.2.2.1)
      (Found.Pnp3380.allS_mono n _ _ hl _ (Found.Pnp3380.slots_wiresL (den R r) (den psL r) fac n l hf.1)))
    (wires_cap n K A Z _ _ hlZ
      (Nat.le_trans (Nat.le_of_eq (Found.Pnp3388.wires_len (den R r) (den psL r) fac l)) (Nat.le_succ_of_le hf.2.1))
      (Found.Pnp3380.allW_mono n _ _ hl _ (Found.Pnp3380.wires_list (den R r) (den psL r) fac n l hf.1)))
    hf.2.2.2.2.2.2.1

/-- **every part value of a formula with QA has code at most CB.** -/
theorem part_code (R : Tm G0 .nat) (psL : Tm G0 (.list .nat)) (hG : 3 <= G) (f : AF) (hf : QA tab r fac n G K A D Z f)
    (v : Ty.D crTy) (hv : SubA (alOf (crOps R psL tab) r) f v) :
    (cV (vc crTy v)).length <= CB n G K A D Z (den R r) (den psL r) :=
  Found.Pnp3397.sub_B (alOf (crOps R psL tab) r) (QA tab r fac n G K A D Z) (QL tab r fac n G K A D Z)
    (fun v => (cV (vc crTy v)).length <= CB n G K A D Z (den R r) (den psL r)) (down_Q tab r fac n G K A D Z)
    (fun g hg => val_A tab r fac n G K A D Z R psL hG g hg) (fun l hl => val_L tab r fac n G K A D Z R psL hG l hl)
    f v hf hv
end

end Found.Pnp3398

#print axioms Found.Pnp3398.code_encC
#print axioms Found.Pnp3398.gate_down
#print axioms Found.Pnp3398.down_Q
#print axioms Found.Pnp3398.slots_cap
#print axioms Found.Pnp3398.wires_cap
#print axioms Found.Pnp3398.val_A
#print axioms Found.Pnp3398.val_L
#print axioms Found.Pnp3398.part_code
