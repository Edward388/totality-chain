/-
  T330 piece 1047. found/Pnp1047 -- the prefix-extension language of a P_RM test is in NP_RM
  (route (a)-3, Karp--Lipton: the oracle of Pnp1044 asks ExtL V; with V decided by a register
  program D within pe e steps, ExtL V has the verifier that reads q and w from enc q w, takes
  r = the number of leading zeros of q (the leading ones of its complement) and p = q with
  r + 1 bits dropped, checks |w| = r and runs D on p ++ w with the clocked universal acceptance
  of Pnp263; every part is computed (CompF), so the verifier is in P_RM and certificates have
  length at most |q|).

  rU, pU: the computed form of unpad (unpad_eq). VX D e: the verifier. bf_vx: [VX D e x] is
  computed. vx_val: on enc q w, VX D e is |w| = rU q and V (pU q ++ w). ext_np: InPrm V gives
  InNPrm (ExtL V).
    * rU, pU, yX, gX, VX; dp0, unpad_eq, rU_le, outBit_ble, cf_rU, cf_pU, cf_yX, cf_gX, cf_acc, bf_outBit,
      bf_lenEq, bf_vx, vx_val, ext_np.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1044
import found.Pnp267
import found.Pnp272
import found.Pnp1013
import found.Pnp262
import found.Owf307

namespace Found.Pnp1047

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (dp)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Owf308 (lead lead_le cf_lead)
open Found.Owf4 (outBit DecRM InPrm InNPrm)
open Found.Pnp272 (cmpl cmpl_cons cmpl_len cf_cmpl)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp965 (sET sET_enc cf_sET)
open Found.Pnp1010 (BF bf_and bf_ble bf_beq)
open Found.Pnp263 (accF cf_accF acc_val)
open Found.Pnp1044 (unpad ExtL)
open Found.Pnp1035 (ext ext_sound ext_complete)

abbrev T : List Bool -> Prop := fun _ => True

def rU (q : List Bool) : Nat := lead (cmpl q)
def pU (q : List Bool) : List Bool := dp (rU q + 1) q

theorem dp0 : forall l : List Bool, dp 0 l = l
  | [] => rfl
  | _ :: _ => rfl

theorem unpad_eq : forall q : List Bool, unpad q = (rU q, pU q)
  | [] => rfl
  | true :: t => by
    show (0, t) = (lead (cmpl (true :: t)), dp (lead (cmpl (true :: t)) + 1) (true :: t))
    rw [cmpl_cons]
    show (0, t) = (0, dp 0 t)
    rw [dp0 t]
  | false :: t => by
    show unpad (false :: t) = (lead (cmpl (false :: t)), dp (lead (cmpl (false :: t)) + 1) (false :: t))
    rw [cmpl_cons]
    show ((unpad t).1 + 1, (unpad t).2) = (lead (cmpl t) + 1, dp (lead (cmpl t) + 1) t)
    rw [unpad_eq t]
    rfl

theorem rU_le (q : List Bool) : rU q <= q.length := by
  have h := lead_le (cmpl q)
  rw [cmpl_len] at h
  exact h

theorem outBit_ble : forall l : List Bool, outBit l = Nat.ble 1 (lead l)
  | [] => rfl
  | false :: _ => rfl
  | true :: _ => rfl

def yX (x : List Bool) : List Bool := pU (fET x) ++ sET x

def gX (D : List Ins) (e : PE) (x : List Bool) : List Bool :=
  enc (tr (pe e (yX x).length)) (enc (Found.Pnp238.encP D) (yX x))

def VX (D : List Ins) (e : PE) (x : List Bool) : Bool :=
  Nat.beq (sET x).length (rU (fET x)) && outBit (accF (gX D e x))

theorem cf_rU : CompF T (fun x => tr (rU (fET x))) :=
  cf_comp T (fun _ => True) (fun x => cmpl (fET x)) (fun y => tr (lead y)) (cf_cmpl T fET cf_fET) (cf_lead _)
    (fun _ _ => True.intro)

theorem cf_pU : CompF T (fun x => pU (fET x)) :=
  Found.Owf275.cf_dp2 T (fun x => tr (rU (fET x) + 1)) fET
    (Found.Pnp267.cf_add T (fun x => rU (fET x)) (fun _ => 1) cf_rU (Found.Owf274.cf_one T)) cf_fET
    (fun x => rU (fET x) + 1) (fun _ _ => rfl)

theorem cf_yX : CompF T yX := Found.Owf274.cf_app2 T _ _ cf_pU cf_sET

theorem cf_gX (D : List Ins) (e : PE) : CompF T (gX D e) :=
  Found.Owf274.cf_cons2 T _ _ (Found.Pnp267.cf_lenpe e yX cf_yX)
    (Found.Owf274.cf_cons2 T _ _ (Found.Pnp271.cf_const T (Found.Pnp238.encP D)) cf_yX)

theorem cf_acc (D : List Ins) (e : PE) : CompF T (fun x => tr (lead (accF (gX D e x)))) :=
  cf_comp T (fun _ => True) (fun x => accF (gX D e x)) (fun y => tr (lead y))
    (cf_comp T Found.Pnp263.UR2 (gX D e) accF (cf_gX D e) cf_accF
      (fun _ _ => Exists.intro _ (Exists.intro _ (Exists.intro _ rfl))))
    (cf_lead _) (fun _ _ => True.intro)

theorem bf_outBit (P : List Bool -> Prop) (f : List Bool -> List Bool) (c : CompF P (fun x => tr (lead (f x)))) :
    BF P (fun x => outBit (f x)) :=
  cf_ext P _ _ (bf_ble P (fun _ => 1) (fun x => lead (f x)) (Found.Owf274.cf_one P) c) (fun x _ => by
    show [outBit (f x)] = [Nat.ble 1 (lead (f x))]
    rw [outBit_ble])

theorem bf_lenEq (P : List Bool -> Prop) (a : List Bool -> List Bool) (b : List Bool -> Nat) (ca : CompF P a)
    (cb : CompF P (fun x => tr (b x))) : BF P (fun x => Nat.beq (a x).length (b x)) :=
  bf_beq P (fun x => (a x).length) b
    (cf_comp P (fun _ => True) a (fun y => tr y.length) ca (Found.Owf222.cf_len _) (fun _ _ => True.intro)) cb

theorem bf_vx (D : List Ins) (e : PE) : BF T (VX D e) :=
  bf_and T (fun x => Nat.beq (sET x).length (rU (fET x))) (fun x => outBit (accF (gX D e x)))
    (bf_lenEq T sET (fun x => rU (fET x)) cf_sET cf_rU)
    (bf_outBit T (fun x => accF (gX D e x)) (cf_acc D e))

theorem vx_val (V : List Bool -> Bool) (D : List Ins) (e : PE) (hD : DecRM D e V) (q w : List Bool) :
    VX D e (enc q w) = (Nat.beq w.length (rU q) && V (pU q ++ w)) := by
  show (Nat.beq (sET (enc q w)).length (rU (fET (enc q w))) &&
      outBit (accF (enc (tr (pe e (pU (fET (enc q w)) ++ sET (enc q w)).length))
        (enc (Found.Pnp238.encP D) (pU (fET (enc q w)) ++ sET (enc q w)))))) = _
  rw [fET_enc, sET_enc]
  obtain ⟨N, yy, hN, hr, hin, ho⟩ := hD (pU q ++ w)
  have hacc : outBit (accF (enc (tr (pe e (pU q ++ w).length)) (enc (Found.Pnp238.encP D) (pU q ++ w)))) =
      outBit (yy 16) := acc_val D (pU q ++ w) (pe e (pU q ++ w).length) N yy hr hin hN
  rw [hacc, ho]

theorem ext_np (V : List Bool -> Bool) (hV : InPrm V) : InNPrm (ExtL V) := by
  obtain ⟨D, e, hD⟩ := hV
  refine ⟨VX D e, PE.x, Found.Pnp262.inP_of_comp (fun x => [VX D e x]) (Found.Owf307.comp_of_cf _ (bf_vx D e)),
    fun q => ⟨fun h => ?_, fun ⟨w, _, hw⟩ => ?_⟩⟩
  · have h' : ext V (rU q) (pU q) = true := by
      have h0 : ext V (unpad q).1 (unpad q).2 = true := h
      rw [unpad_eq] at h0
      exact h0
    obtain ⟨z, hz, hv⟩ := ext_sound V (rU q) (pU q) h'
    refine ⟨z, ?_, ?_⟩
    · show z.length <= q.length
      rw [hz]
      exact rU_le q
    · rw [vx_val V D e hD q z, hv, hz, Found.Pnp20.beq_refl' (rU q)]
      rfl
  · rw [vx_val V D e hD q w] at hw
    cases hb : Nat.beq w.length (rU q) with
    | false =>
      rw [hb] at hw
      cases hw
    | true =>
      cases hv : V (pU q ++ w) with
      | false =>
        rw [hb, hv] at hw
        cases hw
      | true =>
        have hl : w.length = rU q := Nat.eq_of_beq_eq_true hb
        have he := ext_complete V w (pU q) hv
        rw [hl] at he
        show ext V (unpad q).1 (unpad q).2 = true
        rw [unpad_eq]
        exact he

end Found.Pnp1047

#print axioms Found.Pnp1047.dp0
#print axioms Found.Pnp1047.unpad_eq
#print axioms Found.Pnp1047.rU_le
#print axioms Found.Pnp1047.outBit_ble
#print axioms Found.Pnp1047.cf_rU
#print axioms Found.Pnp1047.cf_pU
#print axioms Found.Pnp1047.cf_yX
#print axioms Found.Pnp1047.cf_gX
#print axioms Found.Pnp1047.cf_acc
#print axioms Found.Pnp1047.bf_outBit
#print axioms Found.Pnp1047.bf_lenEq
#print axioms Found.Pnp1047.bf_vx
#print axioms Found.Pnp1047.vx_val
#print axioms Found.Pnp1047.ext_np
