/-
  lib/acc/AccGTMixH.lean — T46 shared library, P vs NP cell 5' (round 1652, MixLB route (g3), step 3): mixed
  MOD_p / bounded AND / NOT circuits over any bottom family that is a RepU (mixB_rep, mixB_exp), and the case of
  bottom gates that are MOD_m-type gates over H-linear polynomials, |H| = s for every gate (hlin_bottom, from
  AccGTHLin.hlin_rep: TH m s terms over one form). hm_exp: such a circuit (MOD_m bottom over AND gates whose
  monomials share at most one variable outside a set of s variables per gate, then l mixed layers) computing MOD_r
  on (m + r B'') p^j variables, with p not dividing m (alpha m = 1 + p q) and m^(tmB l) (m - 1) < m + r B'',
  has (D - 1)^L TmB l >= D^L, L = p^j: the Grolmusz–Tardos Lemma 3.12 situation, deterministic.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGTMixD
import lib.acc.AccGTHLin

namespace LibAccGTMixH
open LibMod LibAccGTClust LibAccGTGlue LibAccGTLayer LibAccGTAnd LibAccGTMixD

/-- the mixed circuit over a bottom family B. -/
def mixCB (k : Nat) (kind : Nat → Nat) (Sz : Nat → Nat) (cc : Nat → Nat → Nat) (ww : Nat → Nat → Nat → Nat)
    (dd : Nat → Nat) (σ : Nat → Nat → Nat → Nat) (B : Nat → (Nat → Bool) → Bool) :
    Nat → Nat → (Nat → Bool) → Bool
  | 0, j, x => B j x
  | l + 1, u, x => cond (Nat.beq (kind l) 0) (layF k (Sz l) (cc l) (ww l) (mixCB k kind Sz cc ww dd σ B l) u x)
      (cond (Nat.beq (kind l) 1) (andG (dd l) (σ l) (mixCB k kind Sz cc ww dd σ B l) u x)
        (notG (mixCB k kind Sz cc ww dd σ B l) u x))

def TmB (k : Nat) (kind : Nat → Nat) (Sz dd : Nat → Nat) (T0 : Nat) : Nat → Nat
  | 0 => T0
  | l + 1 => cond (Nat.beq (kind l) 0) ((TmB k kind Sz dd T0 l * Sz l + 1) ^ k + 1)
      (cond (Nat.beq (kind l) 1) (TmB k kind Sz dd T0 l ^ dd l) (TmB k kind Sz dd T0 l + 1))

def tmB (k : Nat) (kind : Nat → Nat) (dd : Nat → Nat) (t0 : Nat) : Nat → Nat
  | 0 => t0
  | l + 1 => cond (Nat.beq (kind l) 0) (k * tmB k kind dd t0 l)
      (cond (Nat.beq (kind l) 1) (dd l * tmB k kind dd t0 l) (tmB k kind dd t0 l))

/-- **every layer over a RepU bottom is a RepU.** -/
theorem mixB_rep (k : Nat) (hk : 1 ≤ k) (hp : LibZp.Prime1 k) (m N : Nat) (kind : Nat → Nat) (Sz : Nat → Nat)
    (cc : Nat → Nat → Nat) (ww : Nat → Nat → Nat → Nat) (dd : Nat → Nat) (σ : Nat → Nat → Nat → Nat)
    (B : Nat → (Nat → Bool) → Bool) (T0 t0 : Nat) (hB : RepU k m N T0 t0 B) :
    ∀ l, RepU k m N (TmB k kind Sz dd T0 l) (tmB k kind dd t0 l) (mixCB k kind Sz cc ww dd σ B l)
  | 0 => repU_congr k m N T0 t0 B _ (fun _ _ => rfl) hB
  | l + 1 => by
    have ih := mixB_rep k hk hp m N kind Sz cc ww dd σ B T0 t0 hB l
    show RepU k m N (cond (Nat.beq (kind l) 0) ((TmB k kind Sz dd T0 l * Sz l + 1) ^ k + 1)
        (cond (Nat.beq (kind l) 1) (TmB k kind Sz dd T0 l ^ dd l) (TmB k kind Sz dd T0 l + 1)))
      (cond (Nat.beq (kind l) 0) (k * tmB k kind dd t0 l)
        (cond (Nat.beq (kind l) 1) (dd l * tmB k kind dd t0 l) (tmB k kind dd t0 l)))
      (mixCB k kind Sz cc ww dd σ B (l + 1))
    cases h0 : Nat.beq (kind l) 0 with
    | true =>
      exact repU_congr k m N _ _ _ _ (fun u x => by
          show cond (Nat.beq (kind l) 0) _ _ = _
          rw [h0]; rfl)
        (layer_rep k hk hp m N _ _ (Sz l) (cc l) (ww l) _ (repU_repF k m N _ _ (Sz l) _ ih))
    | false =>
      cases h1 : Nat.beq (kind l) 1 with
      | true =>
        exact repU_congr k m N _ _ _ _ (fun u x => by
            show cond (Nat.beq (kind l) 0) _ (cond (Nat.beq (kind l) 1) _ _) = _
            rw [h0, h1]; rfl)
          (and_rep k m N _ _ (dd l) (σ l) _ ih)
      | false =>
        exact repU_congr k m N _ _ _ _ (fun u x => by
            show cond (Nat.beq (kind l) 0) _ (cond (Nat.beq (kind l) 1) _ _) = _
            rw [h0, h1]; rfl)
          (not_rep k m N _ _ _ ih)

/-- **mixed circuits over a RepU bottom need exponentially many terms for MOD_r.** -/
theorem mixB_exp (k : Nat) (hk : 1 ≤ k) (hp : LibZp.Prime1 k) (m : Nat) (hm : 1 ≤ m) (B'' j L r l : Nat)
    (hL : (k + 1) ^ j = L) (hr0 : 0 < r) (hr : md r (m * L) ≠ 0) (kind : Nat → Nat) (Sz : Nat → Nat)
    (cc : Nat → Nat → Nat) (ww : Nat → Nat → Nat → Nat) (dd : Nat → Nat) (σ : Nat → Nat → Nat → Nat)
    (B : Nat → (Nat → Bool) → Bool) (T0 t0 : Nat) (hB0 : RepU k m ((m + r * B'') * L) T0 t0 B)
    (hB : m ^ tmB k kind dd t0 l * (m - 1) < m + r * B'')
    (hf : ∀ x : Nat → Bool, mixCB k kind Sz cc ww dd σ B l 0 x =
      Nat.beq (md r (linF (fun _ => 1) x ((m + r * B'') * L))) 0) :
    ¬ ((LibAccGTBlock.cB (m + r * B'') m - 1) ^ L * TmB k kind Sz dd T0 l < LibAccGTBlock.cB (m + r * B'') m ^ L) := by
  obtain ⟨g, a, K, hg⟩ := mixB_rep k hk hp m ((m + r * B'') * L) kind Sz cc ww dd σ B T0 t0 hB0 l
  refine LibAccGTSym.modr_size_exp k hp hk m hm (tmB k kind dd t0 l) (TmB k kind Sz dd T0 l) B'' j L r hL hr0 hr hB
    (a 0) (g 0) (K 0) (fun x => ?_)
  rw [← hg 0 x, hf x, bv_cast]
  rfl

/-- **H-linear MOD_m gates form a RepU bottom** (TH m s terms, one form each). -/
theorem hlin_bottom (k m N α q s : Nat) (hm : 0 < m) (hα : α * m = 1 + (k + 1) * q) (hs : Nat → Nat → Nat)
    (hN : ∀ j s', hs j s' < N) (h : Nat → Nat → Bool) (A : Nat → Nat → Nat → Nat) (L : Nat → Nat → Nat)
    (c0 : Nat → Nat) :
    RepU k m N (LibAccGTHLin.TH m s) 1 (fun j x => LibAccGTHLin.hG m N (hs j) s (h j) (A j) (L j) (c0 j) x) :=
  ⟨fun j => LibAccGTHLin.gH m α (hs j) s (h j) (A j) (L j) (c0 j),
   fun j => LibAccGTHLin.aH m (hs j) s (A j) (L j),
   fun j => LibAccGTHLin.KH m N α q (hs j) s (h j) (A j) (L j) (c0 j),
   fun j x => LibAccGTHLin.hlin_rep m N (k + 1) α q hm hα (hs j) (hN j) s (h j) (A j) (L j) (c0 j) x⟩

/-- **mixed circuits over H-linear MOD_m bottoms computing MOD_r.** -/
theorem hm_exp (k : Nat) (hk : 1 ≤ k) (hp : LibZp.Prime1 k) (m : Nat) (hm : 1 ≤ m) (α q s : Nat)
    (hα : α * m = 1 + (k + 1) * q) (B'' j L r l : Nat) (hL : (k + 1) ^ j = L) (hr0 : 0 < r) (hr : md r (m * L) ≠ 0)
    (kind : Nat → Nat) (Sz : Nat → Nat) (cc : Nat → Nat → Nat) (ww : Nat → Nat → Nat → Nat) (dd : Nat → Nat)
    (σ : Nat → Nat → Nat → Nat) (hs : Nat → Nat → Nat) (hN : ∀ j' s', hs j' s' < (m + r * B'') * L)
    (h : Nat → Nat → Bool) (A : Nat → Nat → Nat → Nat) (Lf : Nat → Nat → Nat) (c0 : Nat → Nat)
    (hB : m ^ tmB k kind dd 1 l * (m - 1) < m + r * B'')
    (hf : ∀ x : Nat → Bool, mixCB k kind Sz cc ww dd σ
      (fun j' x' => LibAccGTHLin.hG m ((m + r * B'') * L) (hs j') s (h j') (A j') (Lf j') (c0 j') x') l 0 x =
      Nat.beq (md r (linF (fun _ => 1) x ((m + r * B'') * L))) 0) :
    ¬ ((LibAccGTBlock.cB (m + r * B'') m - 1) ^ L * TmB k kind Sz dd (LibAccGTHLin.TH m s) l <
      LibAccGTBlock.cB (m + r * B'') m ^ L) :=
  mixB_exp k hk hp m hm B'' j L r l hL hr0 hr kind Sz cc ww dd σ _ (LibAccGTHLin.TH m s) 1
    (hlin_bottom k m ((m + r * B'') * L) α q s hm hα hs hN h A Lf c0) hB hf

end LibAccGTMixH

#print axioms LibAccGTMixH.mixB_rep
#print axioms LibAccGTMixH.mixB_exp
#print axioms LibAccGTMixH.hlin_bottom
#print axioms LibAccGTMixH.hm_exp
