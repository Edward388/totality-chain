/-
  T330 piece 3402. found/Pnp3402 -- chain 3, step 18t-11h-20x(a): structural caps of the compiler fold values.
  CapV T G B K Sc Kw D v says that v is a fold value encC S W d whose slots have time at most T, kind bounded by G, at
  most K wires each and wire indices at most B, at most Sc slots, whose wires (at most Kw) have indices at most B, and
  whose depth is at most D. Such a value has code length at most the bound of code_encC (cap_code). Every part value of a
  formula with QA of Pnp3398 has CapV for the caps of that piece (part_cap). The operations of the fold, applied to values
  with CapV, will be bounded from these caps (the untaken branches of the token dispatch evaluate them too).
    * CapW, CapS, CapV, cap_code, TC, capA, capL, part_cap.
  CIC dependence: none.
-/
import found.Pnp3398
namespace Found.Pnp3402
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp815 (AF AFL dpA dpL szA szL)
open Found.Pnp3023 (semA semL)
open Found.Pnp3025 (alOf)
open Found.Pnp3332 (WR SR compRF compRL)
open Found.Pnp3334 (wrTy srTy encSR)
open Found.Pnp3336 (crTy encC crOps)
open Found.Pnp3383 (sB wB GKle)
open Found.Pnp3388 (allQ)
open Found.Pnp3393 (SubA)
open Found.Pnp3398 (QA QL)

/-- the wires have indices at most B and there are at most K of them. -/
def CapW (B K : Nat) (W : List WR) : Prop := (forall w, List.Mem w W -> w.1.1 <= B) /\ W.length <= K

/-- the slots are bounded and point below B, and there are at most Sc of them. -/
def CapS (T G B K Sc : Nat) (S : List SR) : Prop :=
  allQ T G K S /\ (forall s, List.Mem s S -> forall w, List.Mem w s.2.2 -> w.1.1 <= B) /\ S.length <= Sc

/-- **a fold value within the caps.** -/
def CapV (T G B K Sc Kw D : Nat) (v : Ty.D crTy) : Prop :=
  Exists fun S : List SR => Exists fun W : List WR => Exists fun d : Nat =>
    v = encC S W d /\ CapS T G B K Sc S /\ CapW B Kw W /\ d <= D

/-- **the code of a capped value.** -/
theorem cap_code (T G B K Sc Kw D : Nat) (hG : 3 <= G) (v : Ty.D crTy) (h : CapV T G B K Sc Kw D v) :
    (cV (vc crTy v)).length <=
      (Sc * (2 * sB T G B K + 2) + 2) + (Sc * (2 * sB T G B K + 2) + 2) + 2 +
      ((Kw * (2 * wB B + 2) + 2) + (Kw * (2 * wB B + 2) + 2) + 2 + (6 * D + 2)) := by
  have ⟨S, W, d, e, hS, hW, hd⟩ := h
  rw [e]
  exact Found.Pnp3398.code_encC S W d _ _ D
    (Found.Pnp3383.slots_le T G B K Sc hG S (fun s hm =>
      ⟨(Found.Pnp3388.allQ_mem T G K S hS.1 s hm).1, (Found.Pnp3388.allQ_mem T G K S hS.1 s hm).2.1, hS.2.1 s hm,
       (Found.Pnp3388.allQ_mem T G K S hS.1 s hm).2.2⟩) hS.2.2)
    (Found.Pnp3383.wires_le B Kw W hW.1 hW.2) hd

/-- the time cap of the slots. -/
def TC (D R : Nat) (ps : List Nat) : Nat := (R + 1) * D + ps.length + 1

section
variable {G0 : List Ty} (tab : Tm G0 (.list (.list (.prod .nat .nat)))) (r : Env G0) (fac : Nat -> List (Nat × Nat))
  (n G K A D Z : Nat)

theorem capA (R : Tm G0 .nat) (psL : Tm G0 (.list .nat)) (f : AF) (hf : QA tab r fac n G K A D Z f) :
    CapV (TC D (den R r) (den psL r)) G (Z * (A + 1) + n) K (Z * (A + 1)) (K + 1) D
      (semA (alOf (crOps R psL tab) r) f) := by
  rw [Found.Pnp3336.sem_crA R psL tab r fac f hf.2.2.2.2.1]
  have hl := Found.Pnp3378.len_compRF (den R r) (den psL r) fac A f hf.2.2.2.1
  have hlZ : szA f * (A + 1) <= Z * (A + 1) := Nat.mul_le_mul_right (A + 1) hf.2.2.2.2.2.2
  have hQ := Found.Pnp3388.allQ_mono _ _ G K (Found.Pnp3388.tm_le (den R r) (den psL r) (dpA f) D hf.2.2.2.2.2.1) _
    (Found.Pnp3388.slotsQ (den R r) (den psL r) fac G K f hf.2.1 hf.2.2.1)
  have hW := Found.Pnp3380.allS_mono n _ _ hl _ (Found.Pnp3380.slots_wires (den R r) (den psL r) fac n f hf.1)
  have hw := Found.Pnp3380.allW_mono n _ _ hl [(compRF (den R r) (den psL r) fac f).2]
    ⟨Found.Pnp3380.wire_out (den R r) (den psL r) fac n f hf.1, True.intro⟩
  exact ⟨_, _, _, rfl,
    ⟨hQ, fun s hm w hw' => Nat.le_trans (Found.Pnp3388.allS_mem n _ _ hW s hm w hw') (Nat.add_le_add_right hlZ n),
      Nat.le_trans hl hlZ⟩,
    ⟨fun w hw' => Nat.le_trans (Found.Pnp3388.allW_mem n _ _ hw w hw') (Nat.add_le_add_right hlZ n),
      Nat.le_add_left 1 K⟩, hf.2.2.2.2.2.1⟩

theorem capL (R : Tm G0 .nat) (psL : Tm G0 (.list .nat)) (l : AFL) (hf : QL tab r fac n G K A D Z l) :
    CapV (TC D (den R r) (den psL r)) G (Z * (A + 1) + n) K (Z * (A + 1)) (K + 1) D
      (semL (alOf (crOps R psL tab) r) l) := by
  rw [Found.Pnp3336.sem_crL R psL tab r fac l hf.2.2.2.2.2.1]
  have hl := Found.Pnp3378.len_compRL (den R r) (den psL r) fac A l hf.2.2.2.2.1
  have hlZ : szL l * (A + 1) <= Z * (A + 1) := Nat.mul_le_mul_right (A + 1) hf.2.2.2.2.2.2.2
  have hQ := Found.Pnp3388.allQ_mono _ _ G K (Found.Pnp3388.tm_le (den R r) (den psL r) (dpL l) D hf.2.2.2.2.2.2.1) _
    (Found.Pnp3388.slotsQL (den R r) (den psL r) fac G K l hf.2.2.1 hf.2.2.2.1)
  have hW := Found.Pnp3380.allS_mono n _ _ hl _ (Found.Pnp3380.slots_wiresL (den R r) (den psL r) fac n l hf.1)
  have hw := Found.Pnp3380.allW_mono n _ _ hl _ (Found.Pnp3380.wires_list (den R r) (den psL r) fac n l hf.1)
  exact ⟨_, _, _, rfl,
    ⟨hQ, fun s hm w hw' => Nat.le_trans (Found.Pnp3388.allS_mem n _ _ hW s hm w hw') (Nat.add_le_add_right hlZ n),
      Nat.le_trans hl hlZ⟩,
    ⟨fun w hw' => Nat.le_trans (Found.Pnp3388.allW_mem n _ _ hw w hw') (Nat.add_le_add_right hlZ n),
      Nat.le_trans (Nat.le_of_eq (Found.Pnp3388.wires_len (den R r) (den psL r) fac l)) (Nat.le_succ_of_le hf.2.1)⟩,
    hf.2.2.2.2.2.2.1⟩

/-- **every part value of a formula with QA is within the caps.** -/
theorem part_cap (R : Tm G0 .nat) (psL : Tm G0 (.list .nat)) (f : AF) (hf : QA tab r fac n G K A D Z f)
    (v : Ty.D crTy) (hv : SubA (alOf (crOps R psL tab) r) f v) :
    CapV (TC D (den R r) (den psL r)) G (Z * (A + 1) + n) K (Z * (A + 1)) (K + 1) D v :=
  Found.Pnp3397.sub_B (alOf (crOps R psL tab) r) (QA tab r fac n G K A D Z) (QL tab r fac n G K A D Z) _
    (Found.Pnp3398.down_Q tab r fac n G K A D Z) (fun g hg => capA tab r fac n G K A D Z R psL g hg)
    (fun l hl => capL tab r fac n G K A D Z R psL l hl) f v hf hv
end

end Found.Pnp3402

#print axioms Found.Pnp3402.cap_code
#print axioms Found.Pnp3402.capA
#print axioms Found.Pnp3402.capL
#print axioms Found.Pnp3402.part_cap
