/-
  lib/acc/AccMixPar.lean — T46 shared library, P vs NP cell 5' (round 1497, parity-tracking and budgeted large gates
  together). Large gates come in two lists: L1 with tracking bits (AccParCirc: each unit changes the gate's count by
  3 d mod 6, d = 0 being the neutral case) and L2 that stay on in every switched state (AccUnitCircRel.St, e.g. by the
  AccRelSt budget). The L2 total is the constant L2.length, the L1 total is AccParCirc.HL of the count (period 6), so
  AccSymLSem.symL still applies: eleven units give a contradiction (mix_par_circ).
    pwr_of_pwd, top_eq, convPM, mix_par_circ
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccParCirc
import lib.acc.AccRelSt
namespace LibAccMixPar
set_option autoImplicit false
open LibMod (md md_add_l)
open LibAccXm6W (cntGW)
open LibAccPatch (ap)
open LibAccUnitW (LtL len_ap)
open LibAccB2Walsh (cntB)
open LibAccFull1Chk (b2t)
open LibAccSymLSem (Sat3 symL)
open LibAccUnitCirc (B Zs AI AddInvU TU FU zs_step ai_step md_step c_step ai_refl six_pos)
open LibAccParCirc (GD UnitC prj PWD Inv HL dsP hl6 hl_eq inv_step inv_refl len_dsP lt_dsP)
open LibAccUnitCircRel (St PWR cnt_allOn)

theorem pwr_of_pwd (n : Nat) (L : List GD) (G : List (List Nat × Nat)) : ∀ us : List UnitC, PWD n L G us → PWR n G us
  | [], _ => trivial
  | _ :: us, h => ⟨⟨h.1.1, h.1.2.1, h.1.2.2.2⟩, h.2.1, pwr_of_pwd n L G us h.2.2⟩

theorem top_eq (v g a b : Nat) (hv : md 6 v = md 6 g) : md 6 (v + a + b) = md 6 (a + (b + g)) := by
  rw [show v + a + b = v + (a + b) by lib_nat, ← md_add_l six_pos, hv, md_add_l six_pos,
    show g + (a + b) = a + (b + g) by lib_nat]

theorem convPM (n : Nat) (L1 : List GD) (L2 G : List (List Nat × Nat)) (psi : Nat → Bool) (x0 : List Bool) (c0 : Nat)
    (hc : ∀ x : List Bool, x.length = n → psi (md 6 (cntGW (prj L1) x + (cntGW L2 x + cntGW G x))) = b2t (cntB x)) :
    ∀ (us : List UnitC) (y : List Bool) (v c : Nat), PWD n L1 G us → y.length = n → Inv x0 c0 y c L1 →
      St L2 us y → Zs y us → AI G x0 y us → md 6 v = md 6 (cntGW G y) → md 4 c = md 4 (cntB y) →
      Sat3 (HL x0 c0 L1) (fun t => psi (md 6 (t + L2.length))) (dsP G x0 us) v c
  | [], y, v, c, _, hy, hI, hs, _, _, hv, hcc => by
    show psi (md 6 (md 6 (v + HL x0 c0 L1 c) + L2.length)) = b2t c
    rw [md_add_l six_pos, ← hl_eq x0 c0 y c L1 hI, ← cnt_allOn L2 y hs, top_eq v (cntGW G y) _ _ hv, hc y hy]
    exact (LibAccUnitSem.b2t_congr (cntB y) c hcc).symm
  | u :: us, y, v, c, hp, hy, hI, hs, hz, ha, hv, hcc => by
    have hl : LtL y.length u.1 := by rw [hy]; exact hp.1.2.1
    refine ⟨convPM n L1 L2 G psi x0 c0 hc us y v c hp.2.2 hy hI hs.1 hz.2 ha.2 hv hcc, ?_⟩
    refine convPM n L1 L2 G psi x0 c0 hc us (ap y (B u)) _ _ hp.2.2 (by rw [len_ap]; exact hy)
      (inv_step x0 c0 u y c hp.1.1 hl hz.1 L1 hp.1.2.2.1 hI) hs.2
      (zs_step G u y hz.1 us hp.2.1 hz.2) (ai_step G x0 u y hz.1 us hp.2.1 hz.2 ha.2) ?_
      (c_step y u hp.1.1 hl hz.1 hp.1.2.2.2 c hcc)
    have h := ha.1
    unfold AddInvU TU FU at h
    rw [hz.1] at h
    exact md_step _ _ _ _ v h hv

/-- **Parity-tracking (or neutral) and always-on large gates together.** -/
theorem mix_par_circ (n : Nat) (L1 : List GD) (L2 G : List (List Nat × Nat)) (psi : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = n → psi (md 6 (cntGW (prj L1) x + (cntGW L2 x + cntGW G x))) = b2t (cntB x))
    (x0 : List Bool) (hx : x0.length = n) (us : List UnitC) (hl : us.length = 11) (hp : PWD n L1 G us)
    (hs : St L2 us x0) (hz : Zs x0 us) : False :=
  symL (HL x0 (cntB x0) L1) (hl6 x0 (cntB x0) L1) (fun t => psi (md 6 (t + L2.length))) (dsP G x0 us)
    (by rw [len_dsP]; exact hl) (lt_dsP G x0 us) (cntGW G x0) (cntB x0)
    (convPM n L1 L2 G psi x0 (cntB x0) hc us x0 (cntGW G x0) (cntB x0) hp hx (inv_refl x0 (cntB x0) L1) hs hz
      (ai_refl G x0 us) rfl rfl)

end LibAccMixPar
#print axioms LibAccMixPar.pwr_of_pwd
#print axioms LibAccMixPar.top_eq
#print axioms LibAccMixPar.convPM
#print axioms LibAccMixPar.mix_par_circ
