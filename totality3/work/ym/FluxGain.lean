/-
  ym/FluxGain — T45, CL1-b3, step 4b, route 3, step 3-5b1g: from a gain of the flux ratio at weak coupling to the condition One.
  Fl g k c: on the box 2^k, 2^k, 2^k, 2^(k+1) at β = 2 g the ratio ratS = Z{(1,2),(0,3)} / Z{(1,2)} is at least c, in the limit of the order
  of truncation.  For the coupling t_k = 1 / (− log ratS) a gain t_(k+1) ≥ t_k + κ t_k² (ym/CloseQ) corresponds to a constant factor for
  the ratio itself, ratS(k+1) ≥ (1 + κ) ratS(k), so no logarithm is needed.
    fl_base    every box with k ≥ 1 has some c > 0 with Fl g k c
    GainAt     at the coupling g, from the step k0 on, the ratio grows by the factor 1 + κ per doubling below the level r
    GainCell   the open statement at weak coupling: for every coupling there is such a k0, with κ and r the same for all couplings.
               The first step k0 has to depend on the coupling: the least classical action of the flux on the lattice changes with k by
               lattice artefacts, and at a fixed k this change is multiplied by β, so a fixed k0 is not expected to work as β grows
    LinkCell   the open statement at the scale reached: a ratio at least ρ on a large box gives One (ym/ClosedOne) for some box
    fl_reach   **GainCell brings the ratio to the level ρ after finitely many doublings, at every coupling**, if ρ (1 + κ) ≤ r
    cell_of    **GainCell and LinkCell give OneCell**, hence the bound of ratS in all large boxes at every coupling
  Neither GainCell nor LinkCell is proved here.  Lean 4 core only, no axioms.
-/
import ym.ClosedOpen
import ym.UpperRat

namespace FluxGain

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing LimLe GSeq BoxDbl SideLim FluxSwap ClosedStep ClosedCyc ClosedOne StartSmall
open TwistBox (St)
open SU2Char (cN)
open YMChain (Pos)

def bk (k : Nat) : St := (2 ^ k, 2 ^ k, 2 ^ k, 2 ^ (k + 1))

theorem bk_big : ∀ k : Nat, 1 ≤ k → Big (bk k)
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | j + 1, _ => ⟨TwistRat.two_le j, TwistRat.two_le j, TwistRat.two_le j, TwistRat.two_le (j + 1)⟩

/-- the ratio of the box k is at least c -/
def Fl (g : Q) (k : Nat) (c : Q) : Prop := Le (cm c (PF (bk k) Fp (b2 g))) (PF (bk k) F2 (b2 g))

theorem fl_mono (g : Q) (hg : ratO.le ratR.zero g) (k : Nat) (hk : 1 ≤ k) (c c' : Q) (h : ratO.le c' c) (f : Fl g k c) : Fl g k c' :=
  le_tran _ _ _ (cm_mono _ _ h _ (pf_nb _ (bk_big k hk) Fp (b2 g) (b2_nn g hg))) f

/-- **a positive lower bound for every box** -/
theorem fl_base (g : Q) (hg : ratO.le ratR.zero g) (k : Nat) (hk : 1 ≤ k) : ∃ c, Pos ratR ratO c ∧ Fl g k c := by
  obtain ⟨B, B0, hB⟩ := (pf_nb _ (bk_big k hk) Fp (b2 g) (b2_nn g hg)).bd
  obtain ⟨e, he, e1⟩ := part (ratR.add ratR.one B) ratR.one (pos_add _ _ one_pos B0) one_pos
  refine ⟨e, he, le_of _ _ (fun m => ?_)⟩
  have z := zn_low _ (bk_big k hk) (TwistBox.sg F2) (b2 g) m
  have a := ratO.mul_nonneg _ _ he.1 (UVRec.to_sub ratR ratO _ _ (hB m).1)
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (LimLe.add_nn _ _ (LimLe.add_nn _ _ a he.1) (UVRec.to_sub ratR ratO _ _ z)) (R2aAbs.leq ratR ratO _ _ ?_)
  show ratR.add (ratR.add _ e) (ratR.add (PF (bk k) F2 (b2 g) m) (ratR.neg ratR.one)) = ratR.add (PF (bk k) F2 (b2 g) m) (ratR.neg (ratR.mul e (PF (bk k) Fp (b2 g) m)))
  rw [← e1]
  lib_ring

/-! ## the two open statements -/

/-- the gain at one coupling from the step k0 on -/
def GainAt (κ r g : Q) (k0 : Nat) : Prop := ∀ k, k0 ≤ k → ∀ c : Q, ratO.le ratR.zero c → ratO.le (ratR.mul (ratR.add ratR.one κ) c) r →
  Fl g k c → Fl g (k + 1) (ratR.mul (ratR.add ratR.one κ) c)

/-- **the gain at weak coupling** (open) -/
def GainCell (κ r : Q) : Prop := ∀ g : Q, ratO.le ratR.zero g → ∃ k0, GainAt κ r g k0

/-- **the link to the condition One** (open) -/
def LinkCell (ρ : Q) : Prop := ∀ g : Q, ratO.le ratR.zero g → ∃ k0, ∀ k, k0 ≤ k → Fl g k ρ → ∃ k' n, sd n = 2 ^ k' ∧ One g n

/-! ## the growth -/

theorem fl_grow (κ r ρ : Q) (k0 : Nat) (hκ : ratO.le ratR.zero κ) (h1 : 1 ≤ k0) (hρ : ratO.le (ratR.mul (ratR.add ratR.one κ) ρ) r) (g : Q) (hg : ratO.le ratR.zero g) (G : GainAt κ r g k0)
    (c : Q) (hc : ratO.le ratR.zero c) (f : Fl g k0 c) : ∀ n, (∃ k, k0 ≤ k ∧ Fl g k ρ) ∨ Fl g (k0 + n) (ratR.add c (ratR.mul (cN ratR n) (ratR.mul κ c)))
  | 0 => Or.inr (fl_mono g hg k0 h1 c _ (R2aAbs.leq ratR ratO _ _ (by
    show ratR.add c (ratR.mul ratR.zero (ratR.mul κ c)) = c
    lib_ring)) f)
  | n + 1 => by
    cases fl_grow κ r ρ k0 hκ h1 hρ g hg G c hc f n with
    | inl h => exact Or.inl h
    | inr h =>
      have n0 := B2Box.cN_nn ratR ratO one_nn n
      have x0 := ratO.mul_nonneg _ _ n0 (ratO.mul_nonneg _ _ hκ hc)
      have d0 := LimLe.add_nn _ _ hc x0
      have hk : k0 ≤ k0 + n := Nat.le_add_right k0 n
      cases ratO.le_total (ratR.mul (ratR.add ratR.one κ) (ratR.add c (ratR.mul (cN ratR n) (ratR.mul κ c)))) r with
      | inl a =>
        refine Or.inr (fl_mono g hg (k0 + n + 1) (Nat.le_trans h1 (Nat.le_trans hk (Nat.le_succ _))) _ _ ?_ (G (k0 + n) hk _ d0 a h))
        apply UVRec.of_sub ratR ratO
        refine ratO.le_trans _ _ _ (ratO.mul_nonneg _ _ hκ x0) (R2aAbs.leq ratR ratO _ _ ?_)
        show _ = ratR.add (ratR.mul (ratR.add ratR.one κ) (ratR.add c (ratR.mul (cN ratR n) (ratR.mul κ c)))) (ratR.neg (ratR.add c (ratR.mul (ratR.add ratR.one (cN ratR n)) (ratR.mul κ c))))
        generalize cN ratR n = q
        lib_ring
      | inr a =>
        refine Or.inl ⟨k0 + n, hk, fl_mono g hg (k0 + n) (Nat.le_trans h1 hk) _ _ ?_ h⟩
        generalize ratR.add c (ratR.mul (cN ratR n) (ratR.mul κ c)) = d at a
        cases ratO.le_total ρ d with
        | inl b => exact b
        | inr b =>
          have u := UVRec.to_sub ratR ratO _ _ (ratO.le_trans _ _ _ hρ a)
          have v := ratO.mul_nonneg _ _ hκ (UVRec.to_sub ratR ratO _ _ b)
          apply UVRec.of_sub ratR ratO
          refine ratO.le_trans _ _ _ (LimLe.add_nn _ _ u v) (R2aAbs.leq ratR ratO _ _ ?_)
          lib_ring

/-- **the level ρ is reached at every coupling** -/
theorem fl_reach (κ r ρ : Q) (k0 : Nat) (hκ : Pos ratR ratO κ) (h1 : 1 ≤ k0) (hρ : ratO.le (ratR.mul (ratR.add ratR.one κ) ρ) r) (g : Q) (hg : ratO.le ratR.zero g) (G : GainAt κ r g k0) :
    ∃ k, k0 ≤ k ∧ Fl g k ρ := by
  obtain ⟨c, hc, f⟩ := fl_base g hg k0 h1
  have ne : ratR.mul κ c ≠ ratR.zero := fun e => by
    obtain ⟨v, _, hv⟩ := part κ ratR.one hκ one_pos
    apply hc.2
    refine Eq.trans (b := ratR.mul (ratR.mul κ v) c) ?_ (Eq.trans (b := ratR.mul v (ratR.mul κ c)) (by lib_ring) ?_)
    · rw [hv]
      lib_ring
    · rw [e]
      lib_ring
  obtain ⟨n, hn⟩ := UpperRat.harchQ (ratR.mul κ c) ρ (ratO.mul_nonneg _ _ hκ.1 hc.1) ne
  cases fl_grow κ r ρ k0 hκ.1 h1 hρ g hg G c hc.1 f n with
  | inl h => exact h
  | inr h =>
    refine ⟨k0 + n, Nat.le_add_right k0 n, fl_mono g hg (k0 + n) (Nat.le_trans h1 (Nat.le_add_right k0 n)) _ _ ?_ h⟩
    cases ratO.le_total ρ (ratR.mul (cN ratR n) (ratR.mul κ c)) with
    | inl a => exact ratO.le_trans _ _ _ a (le_r _ _ hc.1)
    | inr a => exact absurd a hn

/-- **the two statements give OneCell** -/
theorem cell_of (κ r ρ : Q) (hκ : Pos ratR ratO κ) (hρ : ratO.le (ratR.mul (ratR.add ratR.one κ) ρ) r) (G : GainCell κ r) (H : LinkCell ρ) : OneCell := fun g hg => by
  obtain ⟨k0, hG⟩ := G g hg
  obtain ⟨k1, hH⟩ := H g hg
  obtain ⟨k, hk, f⟩ := fl_reach κ r ρ (k0 + k1 + 1) hκ (Nat.succ_le_succ (Nat.zero_le _)) hρ g hg
    (fun k h => hG k (Nat.le_trans (Nat.le_trans (Nat.le_add_right k0 k1) (Nat.le_succ _)) h))
  exact hH k (Nat.le_trans (Nat.le_trans (Nat.le_add_left k1 k0) (Nat.le_succ _)) hk) f

/-- the conclusion for the ratio behind the coupling -/
theorem gain_use (κ r ρ : Q) (hκ : Pos ratR ratO κ) (hρ : ratO.le (ratR.mul (ratR.add ratR.one κ) ρ) r) (G : GainCell κ r) (H : LinkCell ρ)
    (g : Q) (hg : ratO.le ratR.zero g) : ∃ k, ∀ j, Le (fun _ => l 9900) (fun m => TwistRat.ratS (k + j) (b2 g) (od m)) :=
  one_use (cell_of κ r ρ hκ hρ G H) g hg

end FluxGain

#print axioms FluxGain.fl_base
#print axioms FluxGain.fl_grow
#print axioms FluxGain.fl_reach
#print axioms FluxGain.cell_of
#print axioms FluxGain.gain_use
