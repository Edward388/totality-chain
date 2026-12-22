/-
  T330 piece 2463. found/Pnp2463 -- phi0 is computed in polynomial time, and the Sigma_3 language route to S5 without
  hypotheses on phi0 (M8, BF of phi0 step 7).

  phi1 = okS y && (consQ 0 A && (!consQ 1 B || (consQ 2 C && cnfQ))) agrees with phi0 on every input (phi1_eq): when
  the parser fails, okS is false and so is phi0; when it gives (W, f), the input is encSig3 W f with WF W f, okS is
  true, and the scans return consK and cnfO of Pnp2455 (consQ_gen, cnfQ_gen). Each part is a polynomial-time Boolean
  (Pnp2459, Pnp2461, Pnp2462), hence bf_phi0 : BF T phi0, and s5_of_sig3lang: any Boolean function that decides the
  Sigma_3 language Sig3Lang and is not in InAccD gives S5.
    * cnfQ_gen, consQ_gen, phi1, phi1_eq, bf_phi1, bf_phi0, s5_of_sig3lang.
  CIC dependence: none.
-/
import found.Pnp2462
import found.Pnp2456

namespace Found.Pnp2463

set_option autoImplicit false

open LibAccCoEdCnf (Lit joinL)
open LibAccBinCnf (encCnfB)
open LibAccSig3Bin (hdr encSig3 WF Sig3Lang)
open Found.Pnp23 (tr)
open Found.Owf219 (CompF cf_ext)
open Found.Pnp261 (fET cf_fET)
open Found.Pnp266 (wR cf_wR)
open Found.Pnp1010 (BF bf_and bf_or bf_not)
open Found.Pnp2329 (InAccD)
open Found.Pnp2455 (cnfO consK)
open Found.Pnp2460 (scan_val)
open Found.Pnp2461 (T cc hb hb_cons bc qy qA qB qC cnfQ scanIn uLc uCc len_uL len_uC cnf_val ctxOf bf_cnfQ)
open Found.Pnp2462 (consQ bodyOf ctx1L uL1 idC len_uL1 len_idC cnf1 bf_consQ)

theorem enc_sig3 (W : Nat) (f : List (List Lit)) : encSig3 W f = hdr W ++ encCnfB W f := rfl

theorem cnfQ_gen (z : List Bool) (W : Nat) (f : List (List Lit)) (h : WF W f) (hy : qy z = encSig3 W f) :
    cnfQ z = cnfO (qA z) (qB z) (qC z) f 0 := by
  unfold cnfQ scanIn
  rw [hy, enc_sig3, Found.Pnp2458.lead_hdr, Found.Pnp2458.dp_hdr,
    scan_val uLc uCc len_uL len_uC W f [false, true] (ctxOf W (qA z) (qB z) (qC z)), cnf_val W (qA z) (qB z) (qC z) f 0 true h]
  exact hb_cons _ []

theorem consQ_gen (k : Nat) (sel : List Bool -> List Bool) (z : List Bool) (W : Nat) (f : List (List Lit)) (h : WF W f)
    (hy : qy z = encSig3 W f) : consQ k sel z = consK k (sel z) (joinL f) := by
  unfold consQ bodyOf
  rw [hy, enc_sig3, Found.Pnp2458.lead_hdr, Found.Pnp2458.dp_hdr,
    scan_val uL1 idC len_uL1 len_idC W f [true] (ctx1L (tr W) (sel z) (tr k) (encCnfB W f)),
    cnf1 W k (sel z) f h f 0 true h, hb_cons]
  rfl

def phi1 (z : List Bool) : Bool :=
  Found.Pnp2458.okS (qy z) && (consQ 0 qA z && (!consQ 1 qB z || (consQ 2 qC z && cnfQ z)))

theorem phi1_eq (z : List Bool) : phi1 z = Found.Pnp2456.phi0 z := by
  unfold phi1 Found.Pnp2456.phi0 Found.Pnp2456.Phi
  cases hp : Found.Pnp2453.prs (fET z) with
  | none =>
    have hn : Found.Pnp2453.prs (qy z) = none := hp
    rw [Found.Pnp2458.ok_none (qy z) hn]
    rfl
  | some p =>
    cases p with
    | mk W f =>
      have hs : Found.Pnp2453.prs (qy z) = some (W, f) := hp
      have ⟨hy, hw⟩ := Found.Pnp2453.prs_sound (qy z) W f hs
      rw [Found.Pnp2458.ok_some (qy z) W f hs, consQ_gen 0 qA z W f hw hy, consQ_gen 1 qB z W f hw hy,
        consQ_gen 2 qC z W f hw hy, cnfQ_gen z W f hw hy]
      rfl

theorem bf_phi1 : BF T phi1 := by
  have w2 : CompF T (fun z => wR (wR z)) := cc wR wR cf_wR cf_wR
  have cA : CompF T qA := cc wR fET cf_wR cf_fET
  have cB : CompF T qB := cc (fun z => wR (wR z)) fET w2 cf_fET
  have cC : CompF T qC := cc (fun z => wR (wR z)) wR w2 cf_wR
  have bOk : BF T (fun z => Found.Pnp2458.okS (qy z)) := bc Found.Pnp2458.okS qy cf_fET Found.Pnp2459.bf_okS
  exact bf_and T _ _ bOk (bf_and T _ _ (bf_consQ 0 qA cA) (bf_or T _ _ (bf_not T _ (bf_consQ 1 qB cB))
    (bf_and T _ _ (bf_consQ 2 qC cC) bf_cnfQ)))

/-- **phi0 is computed in polynomial time.** -/
theorem bf_phi0 : BF T Found.Pnp2456.phi0 :=
  cf_ext T _ _ bf_phi1 (fun z _ => by
    show [Found.Pnp2456.phi0 z] = [phi1 z]
    rw [phi1_eq])

/-- **S5 from the Sigma_3 language, with no hypothesis on phi0.** -/
theorem s5_of_sig3lang (L : List Bool -> Bool) (hL : forall y, L y = true <-> Sig3Lang y) (hn : Not (InAccD L)) :
    Found.Pnp2329.S5 :=
  Found.Pnp2456.s5_of_lang bf_phi0 L hL hn

end Found.Pnp2463

#print axioms Found.Pnp2463.enc_sig3
#print axioms Found.Pnp2463.cnfQ_gen
#print axioms Found.Pnp2463.consQ_gen
#print axioms Found.Pnp2463.phi1_eq
#print axioms Found.Pnp2463.bf_phi1
#print axioms Found.Pnp2463.bf_phi0
#print axioms Found.Pnp2463.s5_of_sig3lang
