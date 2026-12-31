/-
  lib/acc/AccTop6BigM.lean — T46 shared library, P vs NP cell 5' (round 680). **Absorbing large gates with the count
  mod 6.** In a depth-2 MOD_6 circuit Cs ++ Cb under a MOD_6 top table computing bit 1 of the count, take a free mask
  m (other inputs 0). If every gate of Cb has the same weight w_g mod 6 at every free position, Cb contributes a
  function of the count mod 6 (bigM_sum), and if every gate of Cs sees the mask at most once, the mask has fewer than
  11 free positions (big_mask, via AccTop6M6.circ_m6). No grouping of inputs is needed.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTop6M6
import lib.acc.AccTop6Big
namespace LibAccTop6BigM
set_option autoImplicit false
open LibAccB2Forms (bit1)
open LibAccEisRun (cnt)
open LibAccTop6G (getB)
open LibAccTop6C (ce fm topsum Gate fill fill_len cnt_fill getB_fill_f)
open LibAccTop6Big (omega fm_psum psum_cong6 topsum_app)
open LibAccTop6M6 (circ_m6)
open LibMod (md)

theorem bigM_sum (m : List Bool) : ∀ Cb : List Gate,
    (∀ g, g ∈ Cb → ∃ w, ∀ p, getB m p = true → md 6 (omega g.1 p) = md 6 w) →
    ∃ F : Nat → Nat, ∀ z : List Bool, z.length = cnt m → topsum (fill m z) Cb = F (md 6 (cnt z))
  | [], _ => ⟨fun _ => 0, fun _ _ => rfl⟩
  | g :: Cb, hb => by
    obtain ⟨F, hF⟩ := bigM_sum m Cb (fun g' hg' => hb g' (List.Mem.tail _ hg'))
    obtain ⟨w, hw⟩ := hb g (List.Mem.head _)
    refine ⟨fun r => g.2 (md 6 (w * r)) + F r, fun z hz => ?_⟩
    show g.2 (md 6 (fm (fill m z) g.1)) + topsum (fill m z) Cb = g.2 (md 6 (w * md 6 (cnt z))) + F (md 6 (cnt z))
    have hv : md 6 (fm (fill m z) g.1) = md 6 (w * md 6 (cnt z)) := by
      rw [fm_psum, psum_cong6 w _ _ (fun p hp => hw p (by
        cases hmp : getB m p with
        | true => rfl
        | false => rw [getB_fill_f m z p hmp] at hp; exact Bool.noConfusion hp)),
        cnt_fill m z hz, LibMod.md_mul_r (Nat.succ_pos 5)]
    rw [hv, hF z hz]

/-- **Large gates of equal weight on the free positions, small gates seeing the mask at most once: fewer than 11
    free positions.** -/
theorem big_mask (Cs Cb : List Gate) (h : Nat → Bool) (m : List Bool)
    (hC : ∀ x : List Bool, x.length = m.length → h (md 6 (topsum x (Cs ++ Cb))) = bit1 (cnt x))
    (hce : ∀ g, g ∈ Cs → ce m g.1 ≤ 1)
    (hbig : ∀ g, g ∈ Cb → ∃ w, ∀ p, getB m p = true → md 6 (omega g.1 p) = md 6 w) : cnt m < 11 := by
  have h6 : (0 : Nat) < 6 := Nat.succ_pos 5
  obtain ⟨F, hF⟩ := bigM_sum m Cb hbig
  apply circ_m6 Cs (fun a r => h (md 6 (a + F r))) m _ hce
  intro z hz
  show h (md 6 (md 6 (topsum (fill m z) Cs) + F (md 6 (cnt (fill m z))))) = bit1 (cnt (fill m z))
  rw [LibMod.md_add_l h6, cnt_fill m z hz, ← hF z hz, ← topsum_app, ← cnt_fill m z hz]
  exact hC (fill m z) (fill_len m z)

end LibAccTop6BigM

#print axioms LibAccTop6BigM.bigM_sum
#print axioms LibAccTop6BigM.big_mask
