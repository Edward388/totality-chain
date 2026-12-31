/-
  lib/acc/AccUnitCircRel.lean — T46 shared library, P vs NP cell 5' (round 1489, unit_circ with relatively neutral
  units). AccUnitCirc.unit_circ asks every unit to keep each large gate's count mod 6 (Neut). A large gate's output
  only records whether its count is 0 mod 6 (AccRelNeut.gW_rel), so it is enough that in every one of the 2^m states
  reached by switching units every large gate is on (St). unit_circ_rel: eleven units with count steps 1 mod 4,
  pairwise conditions as in unit_circ, no Neut, and all large gates on in all states, give a contradiction.
    AllOn, St, PWR (definitions); cnt_allOn, convR, unit_circ_rel
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccUnitCirc
namespace LibAccUnitCircRel
set_option autoImplicit false
open LibMod (md md_add_l)
open LibAccXm6W (gW cntGW)
open LibAccPatch (ap)
open LibAccUnitW (csum Nodup LtL len_ap)
open LibAccB2Walsh (cntB)
open LibAccFull1Chk (b2t)
open LibAccUnitSem (SatU unit_sem)
open LibAccUnitCirc (A B Hd Zs AI dU zs_step ai_step c_step md_step len_dU e1_dU ai_refl six_pos)

/-- Every gate of the list is on at y. -/
def AllOn : List (List Nat × Nat) → List Bool → Prop
  | [], _ => True
  | (ws, c) :: L, y => gW ws c y = true ∧ AllOn L y

/-- In every state reached from y by switching units of the list, every gate of L is on. -/
def St (L : List (List Nat × Nat)) : List LibAccUnitCirc.Unit → List Bool → Prop
  | [], y => AllOn L y
  | u :: us, y => St L us y ∧ St L us (ap y (B u))

/-- Unit conditions of unit_circ without large-gate neutrality. -/
def PWR (n : Nat) (G : List (List Nat × Nat)) : List LibAccUnitCirc.Unit → Prop
  | [] => True
  | u :: us => (Nodup u.1 ∧ LtL n u.1 ∧ md 4 (csum u.1 u.2.2 + 3 * csum u.1 u.2.1) = 1) ∧ Hd G u us ∧ PWR n G us

theorem cnt_allOn : ∀ (L : List (List Nat × Nat)) (y : List Bool), AllOn L y → cntGW L y = L.length
  | [], _, _ => rfl
  | (ws, c) :: L, y, h => by
    show cond (gW ws c y) (cntGW L y + 1) (cntGW L y) = L.length + 1
    rw [h.1, cnt_allOn L y h.2]
    rfl

theorem convR (n : Nat) (L G : List (List Nat × Nat)) (psi : Nat → Bool) (x0 : List Bool)
    (hc : ∀ x : List Bool, x.length = n → psi (md 6 (cntGW L x + cntGW G x)) = b2t (cntB x)) :
    ∀ (us : List LibAccUnitCirc.Unit) (y : List Bool) (v c : Nat), PWR n G us → y.length = n → St L us y → Zs y us →
      AI G x0 y us → md 6 v = md 6 (cntGW G y) → md 4 c = md 4 (cntB y) →
      SatU (fun t => psi (md 6 (t + L.length))) (dU G x0 us) v c
  | [], y, v, c, _, hy, hs, _, _, hv, hcc => by
    have hK : cntGW L y = L.length := cnt_allOn L y hs
    show psi (md 6 (md 6 v + L.length)) = b2t c
    rw [md_add_l six_pos, LibMod.md_add six_pos v L.length, hv, ← LibMod.md_add six_pos,
      show cntGW G y + L.length = cntGW L y + cntGW G y by rw [hK]; exact Nat.add_comm _ _, hc y hy]
    exact (LibAccUnitSem.b2t_congr (cntB y) c hcc).symm
  | u :: us, y, v, c, hp, hy, hs, hz, ha, hv, hcc => by
    have hl : LtL y.length u.1 := by rw [hy]; exact hp.1.2.1
    refine ⟨convR n L G psi x0 hc us y v c hp.2.2 hy hs.1 hz.2 ha.2 hv hcc, ?_⟩
    refine convR n L G psi x0 hc us (ap y (B u)) _ _ hp.2.2 (by rw [len_ap]; exact hy) hs.2
      (zs_step G u y hz.1 us hp.2.1 hz.2) (ai_step G x0 u y hz.1 us hp.2.1 hz.2 ha.2) ?_
      (c_step y u hp.1.1 hl hz.1 hp.1.2.2 c hcc)
    have h := ha.1
    unfold LibAccUnitCirc.AddInvU LibAccUnitCirc.TU LibAccUnitCirc.FU at h
    rw [hz.1] at h
    exact md_step _ _ _ _ v h hv

/-- **unit_circ with relatively neutral units.** -/
theorem unit_circ_rel (n : Nat) (L G : List (List Nat × Nat)) (psi : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = n → psi (md 6 (cntGW L x + cntGW G x)) = b2t (cntB x))
    (x0 : List Bool) (hx : x0.length = n) (us : List LibAccUnitCirc.Unit) (hl : us.length = 11) (hp : PWR n G us)
    (hs : St L us x0) (hz : Zs x0 us) : False :=
  unit_sem (fun t => psi (md 6 (t + L.length))) (dU G x0 us) (by rw [len_dU]; exact hl) (e1_dU G x0 us)
    (cntGW G x0) (cntB x0)
    (convR n L G psi x0 hc us x0 (cntGW G x0) (cntB x0) hp hx hs hz (ai_refl G x0 us) rfl rfl)

end LibAccUnitCircRel
#print axioms LibAccUnitCircRel.AllOn
#print axioms LibAccUnitCircRel.St
#print axioms LibAccUnitCircRel.PWR
#print axioms LibAccUnitCircRel.cnt_allOn
#print axioms LibAccUnitCircRel.convR
#print axioms LibAccUnitCircRel.unit_circ_rel
