/-
  T330 piece 2210. found/Pnp2210 -- the padded language of an NP language is in NP (4th cell, attack
  (A1), third piece).

  InNPc L: a computed verifier V (CompF on every string) that is sound for every witness (accepting
  means L x) and complete with witnesses of length at most pe b |x|; it gives InNPrm L (npc_np).
  vPad g V checks the padding length (lead q = g |unU q|, by cf_eq2 and beq_tr) and runs V on the
  instance unU q: tk (bitv check) (V (enc (unU q) w)) has first bit check && the first bit of V
  (ob_tk, vPad_val). If g |unU q| is computed, vPad g V is computed (cf_vPad), and InNPc L gives
  InNPc (padLU g L) with the same witness bound, since |unU q| <= |q| (unU_le) and pe is monotone
  (np_pad).
    * InNPc, npc_np, ob_tk, dp_le, unU_le, vPad, vPad_val, cf_vPad, np_pad.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2209
import found.Pnp2181
import found.Pnp305
import found.Owf310

namespace Found.Pnp2210

set_option autoImplicit false

open Found.Pnp3 (PE pe pe_mono)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf1 (beqL)
open Found.Owf4 (InNPrm outBit)
open Found.Owf37 (tk dp)
open Found.Owf219 (CompF cf_comp)
open Found.Owf274 (cf_cons2)
open Found.Owf275 (cf_tk2)
open Found.Owf305 (bitv)
open Found.Owf308 (lead cf_lead)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp2181 (sET sET_enc cf_sET)
open Found.Pnp2209 (unU cf_unU padLU)

/-- NP with a computed verifier, sound for every witness. -/
def InNPc (L : List Bool -> Bool) : Prop :=
  Exists fun V : List Bool -> List Bool => Exists fun b : PE =>
    CompF (fun _ => True) V /\
    (forall x w, outBit (V (enc x w)) = true -> L x = true) /\
    (forall x, L x = true -> Exists fun w : List Bool => w.length <= pe b x.length /\ outBit (V (enc x w)) = true)

theorem npc_np (L : List Bool -> Bool) (h : InNPc L) : InNPrm L :=
  match h with
  | Exists.intro V (Exists.intro b hV) =>
    Exists.intro (fun z => outBit (V z)) (Exists.intro b (And.intro
      (Found.Pnp262.inP_of_comp V (Found.Pnp260.comp_of_cfT V hV.1))
      (fun x => Iff.intro (fun hx => hV.2.2 x hx)
        (fun hw => match hw with
          | Exists.intro w hw' => hV.2.1 x w hw'.2))))

theorem ob_tk (b : Bool) (Y : List Bool) : outBit (tk (bitv b) Y) = (b && outBit Y) :=
  match b, Y with
  | false, [] => rfl
  | false, _ :: _ => rfl
  | true, [] => rfl
  | true, _ :: _ => rfl

theorem dp_le : forall (n : Nat) (l : List Bool), (dp n l).length <= l.length
  | 0, [] => Nat.le_refl _
  | 0, _ :: _ => Nat.le_refl _
  | _ + 1, [] => Nat.le_refl _
  | n + 1, _ :: l => Nat.le_trans (dp_le n l) (Nat.le_succ _)

theorem unU_le (q : List Bool) : (unU q).length <= q.length :=
  Nat.le_trans (dp_le 1 _) (dp_le (lead q) q)

/-- The padded verifier: check the padding length, then run V on the instance. -/
def vPad (g : Nat -> Nat) (V : List Bool -> List Bool) (z : List Bool) : List Bool :=
  tk (bitv (beqL (tr (lead (fET z))) (tr (g (unU (fET z)).length)))) (V (enc (unU (fET z)) (sET z)))

theorem vPad_val (g : Nat -> Nat) (V : List Bool -> List Bool) (q w : List Bool) :
    outBit (vPad g V (enc q w)) = (Nat.beq (lead q) (g (unU q).length) && outBit (V (enc (unU q) w))) := by
  unfold vPad
  rw [fET_enc, sET_enc, Found.Pnp305.beq_tr, ob_tk]

theorem cf_vPad (g : Nat -> Nat) (V : List Bool -> List Bool)
    (cg : CompF (fun _ => True) (fun q => tr (g (unU q).length))) (cV : CompF (fun _ => True) V) :
    CompF (fun _ => True) (vPad g V) := by
  have c1 : CompF (fun _ => True) (fun z => tr (lead (fET z))) :=
    cf_comp _ (fun _ => True) fET (fun q => tr (lead q)) cf_fET (cf_lead _) (fun _ _ => True.intro)
  have c2 : CompF (fun _ => True) (fun z => tr (g (unU (fET z)).length)) :=
    cf_comp _ (fun _ => True) fET (fun q => tr (g (unU q).length)) cf_fET cg (fun _ _ => True.intro)
  have ce := Found.Owf310.cf_eq2 _ _ _ c1 c2
  have cu : CompF (fun _ => True) (fun z => unU (fET z)) :=
    cf_comp _ (fun _ => True) fET unU cf_fET (cf_unU _) (fun _ _ => True.intro)
  have cp : CompF (fun _ => True) (fun z => enc (unU (fET z)) (sET z)) := cf_cons2 _ _ _ cu cf_sET
  have cv : CompF (fun _ => True) (fun z => V (enc (unU (fET z)) (sET z))) :=
    cf_comp _ (fun _ => True) _ V cp cV (fun _ _ => True.intro)
  exact cf_tk2 _ _ _ ce cv (fun z => bitv (beqL (tr (lead (fET z))) (tr (g (unU (fET z)).length))))
    (fun _ _ => rfl)

theorem and_l (a b : Bool) (h : (a && b) = true) : a = true :=
  match a, b, h with
  | true, _, _ => rfl

theorem and_r (a b : Bool) (h : (a && b) = true) : b = true :=
  match a, b, h with
  | true, true, _ => rfl

/-- The padded language of an NP language is in NP. -/
theorem np_pad (g : Nat -> Nat) (L : List Bool -> Bool)
    (cg : CompF (fun _ => True) (fun q => tr (g (unU q).length))) (hL : InNPc L) :
    InNPc (padLU g L) :=
  match hL with
  | Exists.intro V (Exists.intro b hV) =>
    Exists.intro (vPad g V) (Exists.intro b (And.intro (cf_vPad g V cg hV.1) (And.intro
      (fun q w h => by
        rw [vPad_val] at h
        unfold padLU
        rw [and_l _ _ h, hV.2.1 (unU q) w (and_r _ _ h)]
        rfl)
      (fun q h =>
        have hb : Nat.beq (lead q) (g (unU q).length) = true := by
          unfold padLU at h
          exact and_l _ _ h
        have hl : L (unU q) = true := by
          unfold padLU at h
          exact and_r _ _ h
        match hV.2.2 (unU q) hl with
        | Exists.intro w hw =>
          Exists.intro w (And.intro (Nat.le_trans hw.1 (pe_mono _ _ (unU_le q) b))
            (by rw [vPad_val, hb, hw.2]; rfl))))))

end Found.Pnp2210

#print axioms Found.Pnp2210.InNPc
#print axioms Found.Pnp2210.npc_np
#print axioms Found.Pnp2210.ob_tk
#print axioms Found.Pnp2210.dp_le
#print axioms Found.Pnp2210.unU_le
#print axioms Found.Pnp2210.vPad
#print axioms Found.Pnp2210.vPad_val
#print axioms Found.Pnp2210.cf_vPad
#print axioms Found.Pnp2210.and_l
#print axioms Found.Pnp2210.and_r
#print axioms Found.Pnp2210.np_pad
