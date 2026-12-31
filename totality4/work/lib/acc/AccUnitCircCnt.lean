/-
  lib/acc/AccUnitCircCnt.lean — T46 shared library, P vs NP cell 5' (round 1499, unit_circ when only the number of large
  gates on is kept). The top reads the number of gates on mod 6, so AccUnitCircFix.unit_circ_fix needs less than
  every large gate keeping its output: it is enough that in every switched state the number of large gates on equals
  its value at the base input x0 (StC). Large gates may then trade outputs among themselves.
    StC (definition); convC, unit_circ_cnt
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccUnitCircFix
namespace LibAccUnitCircCnt
set_option autoImplicit false
open LibMod (md md_add_l)
open LibAccXm6W (gW cntGW)
open LibAccPatch (ap)
open LibAccUnitW (csum Nodup LtL len_ap)
open LibAccB2Walsh (cntB)
open LibAccFull1Chk (b2t)
open LibAccUnitSem (SatU unit_sem)
open LibAccUnitCirc (A B Hd Zs AI dU zs_step ai_step c_step md_step len_dU e1_dU ai_refl six_pos)

open LibAccUnitCircRel (PWR)

/-- In every state reached from y by switching units of the list, the number of gates of L on is its x0 value. -/
def StC (L : List (List Nat × Nat)) (x0 : List Bool) : List LibAccUnitCirc.Unit → List Bool → Prop
  | [], y => cntGW L y = cntGW L x0
  | u :: us, y => StC L x0 us y ∧ StC L x0 us (ap y (B u))

theorem convC (n : Nat) (L G : List (List Nat × Nat)) (psi : Nat → Bool) (x0 : List Bool)
    (hc : ∀ x : List Bool, x.length = n → psi (md 6 (cntGW L x + cntGW G x)) = b2t (cntB x)) :
    ∀ (us : List LibAccUnitCirc.Unit) (y : List Bool) (v c : Nat), PWR n G us → y.length = n → StC L x0 us y → Zs y us →
      AI G x0 y us → md 6 v = md 6 (cntGW G y) → md 4 c = md 4 (cntB y) →
      SatU (fun t => psi (md 6 (t + cntGW L x0))) (dU G x0 us) v c
  | [], y, v, c, _, hy, hs, _, _, hv, hcc => by
    have hK : cntGW L y = cntGW L x0 := hs
    show psi (md 6 (md 6 v + cntGW L x0)) = b2t c
    rw [md_add_l six_pos, LibMod.md_add six_pos v (cntGW L x0), hv, ← LibMod.md_add six_pos,
      show cntGW G y + cntGW L x0 = cntGW L y + cntGW G y by rw [hK]; exact Nat.add_comm _ _, hc y hy]
    exact (LibAccUnitSem.b2t_congr (cntB y) c hcc).symm
  | u :: us, y, v, c, hp, hy, hs, hz, ha, hv, hcc => by
    have hl : LtL y.length u.1 := by rw [hy]; exact hp.1.2.1
    refine ⟨convC n L G psi x0 hc us y v c hp.2.2 hy hs.1 hz.2 ha.2 hv hcc, ?_⟩
    refine convC n L G psi x0 hc us (ap y (B u)) _ _ hp.2.2 (by rw [len_ap]; exact hy) hs.2
      (zs_step G u y hz.1 us hp.2.1 hz.2) (ai_step G x0 u y hz.1 us hp.2.1 hz.2 ha.2) ?_
      (c_step y u hp.1.1 hl hz.1 hp.1.2.2 c hcc)
    have h := ha.1
    unfold LibAccUnitCirc.AddInvU LibAccUnitCirc.TU LibAccUnitCirc.FU at h
    rw [hz.1] at h
    exact md_step _ _ _ _ v h hv

/-- **unit_circ when the number of large gates on is kept.** -/
theorem unit_circ_cnt (n : Nat) (L G : List (List Nat × Nat)) (psi : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = n → psi (md 6 (cntGW L x + cntGW G x)) = b2t (cntB x))
    (x0 : List Bool) (hx : x0.length = n) (us : List LibAccUnitCirc.Unit) (hl : us.length = 11) (hp : PWR n G us)
    (hs : StC L x0 us x0) (hz : Zs x0 us) : False :=
  unit_sem (fun t => psi (md 6 (t + cntGW L x0))) (dU G x0 us) (by rw [len_dU]; exact hl) (e1_dU G x0 us)
    (cntGW G x0) (cntB x0)
    (convC n L G psi x0 hc us x0 (cntGW G x0) (cntB x0) hp hx hs hz (ai_refl G x0 us) rfl rfl)

end LibAccUnitCircCnt
#print axioms LibAccUnitCircCnt.StC
#print axioms LibAccUnitCircCnt.convC
#print axioms LibAccUnitCircCnt.unit_circ_cnt
