/-
  lib/acc/AccGTComp.lean — T46 shared library, P vs NP cell 5' (round 1656, MixLB route (g3), step 7): circuits commute
  with input maps. For any map phi of inputs, the mixed circuit (AccGTMixH.mixCB) over the bottoms B j (phi y) is the
  original circuit at phi y (mix_comp). With phi = the restriction xr idx n (AccGTRestr), a circuit computing MOD_r
  on N inputs restricts to a circuit computing MOD_r on the n kept inputs (restr_modr), so the lower bound of
  AccGTMixH.mixB_exp applies as soon as the restricted bottoms have a uniform representation (full_exp), e.g. after
  a restriction on which every bottom gate becomes linear. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGTRestr

namespace LibAccGTComp
open LibMod LibAccGTClust LibAccGTGlue LibAccGTLayer LibAccGTAnd LibAccGTMixH LibAccGTRestr
open LibAccCoverB (sumN sum_congr)

theorem andL_congr : ∀ (d : Nat) (f g : Nat → Bool), (∀ q, q < d → f q = g q) → andL d f = andL d g
  | 0, _, _, _ => rfl
  | d + 1, f, g, h => by
    show (f 0 && andL d (fun q => f (q + 1))) = (g 0 && andL d (fun q => g (q + 1)))
    rw [h 0 (Nat.succ_pos d), andL_congr d (fun q => f (q + 1)) (fun q => g (q + 1))
      (fun q hq => h (q + 1) (Nat.succ_lt_succ hq))]

/-- **circuits commute with input maps.** -/
theorem mix_comp (k : Nat) (kind : Nat → Nat) (Sz : Nat → Nat) (cc : Nat → Nat → Nat) (ww : Nat → Nat → Nat → Nat)
    (dd : Nat → Nat) (σ : Nat → Nat → Nat → Nat) (B : Nat → (Nat → Bool) → Bool) (φ : (Nat → Bool) → Nat → Bool) :
    ∀ l u y, mixCB k kind Sz cc ww dd σ (fun j y' => B j (φ y')) l u y = mixCB k kind Sz cc ww dd σ B l u (φ y)
  | 0, _, _ => rfl
  | l + 1, u, y => by
    have ih := mix_comp k kind Sz cc ww dd σ B φ l
    show cond (Nat.beq (kind l) 0) (layF k (Sz l) (cc l) (ww l) (mixCB k kind Sz cc ww dd σ (fun j y' => B j (φ y')) l) u y)
        (cond (Nat.beq (kind l) 1) (andG (dd l) (σ l) (mixCB k kind Sz cc ww dd σ (fun j y' => B j (φ y')) l) u y)
          (notG (mixCB k kind Sz cc ww dd σ (fun j y' => B j (φ y')) l) u y)) =
      cond (Nat.beq (kind l) 0) (layF k (Sz l) (cc l) (ww l) (mixCB k kind Sz cc ww dd σ B l) u (φ y))
        (cond (Nat.beq (kind l) 1) (andG (dd l) (σ l) (mixCB k kind Sz cc ww dd σ B l) u (φ y))
          (notG (mixCB k kind Sz cc ww dd σ B l) u (φ y)))
    have eL : layF k (Sz l) (cc l) (ww l) (mixCB k kind Sz cc ww dd σ (fun j y' => B j (φ y')) l) u y =
        layF k (Sz l) (cc l) (ww l) (mixCB k kind Sz cc ww dd σ B l) u (φ y) := by
      show Nat.beq (md (k + 1) (cc l u + sumN (fun j => ww l u j * bv (mixCB k kind Sz cc ww dd σ (fun j y' => B j (φ y')) l j y)) (Sz l))) 0 =
        Nat.beq (md (k + 1) (cc l u + sumN (fun j => ww l u j * bv (mixCB k kind Sz cc ww dd σ B l j (φ y))) (Sz l))) 0
      rw [sum_congr _ _ (Sz l) (fun j _ => by rw [ih j y])]
    have eA : andG (dd l) (σ l) (mixCB k kind Sz cc ww dd σ (fun j y' => B j (φ y')) l) u y =
        andG (dd l) (σ l) (mixCB k kind Sz cc ww dd σ B l) u (φ y) :=
      andL_congr (dd l) _ _ (fun q _ => ih (σ l u q) y)
    have eN : notG (mixCB k kind Sz cc ww dd σ (fun j y' => B j (φ y')) l) u y =
        notG (mixCB k kind Sz cc ww dd σ B l) u (φ y) := by
      show (!(mixCB k kind Sz cc ww dd σ (fun j y' => B j (φ y')) l u y)) = !(mixCB k kind Sz cc ww dd σ B l u (φ y))
      rw [ih u y]
    rw [eL, eA, eN]

/-- **MOD_r survives restrictions.** -/
theorem restr_modr (k : Nat) (kind : Nat → Nat) (Sz : Nat → Nat) (cc : Nat → Nat → Nat) (ww : Nat → Nat → Nat → Nat)
    (dd : Nat → Nat) (σ : Nat → Nat → Nat → Nat) (B : Nat → (Nat → Bool) → Bool) (l r N n : Nat) (idx : Nat → Nat)
    (hi : ∀ i j, i < n → j < n → idx i = idx j → i = j) (hN : ∀ i, i < n → idx i < N)
    (hf : ∀ x : Nat → Bool, mixCB k kind Sz cc ww dd σ B l 0 x = Nat.beq (md r (linF (fun _ => 1) x N)) 0) :
    ∀ y : Nat → Bool, mixCB k kind Sz cc ww dd σ (fun j y' => B j (xr idx n y')) l 0 y =
      Nat.beq (md r (linF (fun _ => 1) y n)) 0 := by
  intro y
  rw [mix_comp k kind Sz cc ww dd σ B (xr idx n) l 0 y, hf (xr idx n y), cnt_xr idx y N n hi hN]

/-- **the lower bound after a restriction.** A mixed circuit computing MOD_r on N inputs, whose bottoms become
    uniformly representable (T0 terms over t0 forms) after fixing all but (m + r B'') p^j inputs to 0. -/
theorem full_exp (k : Nat) (hk : 1 ≤ k) (hp : LibZp.Prime1 k) (m : Nat) (hm : 1 ≤ m) (B'' j L r l : Nat)
    (hL : (k + 1) ^ j = L) (hr0 : 0 < r) (hr : md r (m * L) ≠ 0) (kind : Nat → Nat) (Sz : Nat → Nat)
    (cc : Nat → Nat → Nat) (ww : Nat → Nat → Nat → Nat) (dd : Nat → Nat) (σ : Nat → Nat → Nat → Nat)
    (N : Nat) (B : Nat → (Nat → Bool) → Bool) (T0 t0 : Nat) (idx : Nat → Nat)
    (hi : ∀ i j, i < (m + r * B'') * L → j < (m + r * B'') * L → idx i = idx j → i = j)
    (hN : ∀ i, i < (m + r * B'') * L → idx i < N)
    (hB0 : RepU k m ((m + r * B'') * L) T0 t0 (fun u y => B u (xr idx ((m + r * B'') * L) y)))
    (hB : m ^ tmB k kind dd t0 l * (m - 1) < m + r * B'')
    (hf : ∀ x : Nat → Bool, mixCB k kind Sz cc ww dd σ B l 0 x = Nat.beq (md r (linF (fun _ => 1) x N)) 0) :
    ¬ ((LibAccGTBlock.cB (m + r * B'') m - 1) ^ L * TmB k kind Sz dd T0 l < LibAccGTBlock.cB (m + r * B'') m ^ L) :=
  mixB_exp k hk hp m hm B'' j L r l hL hr0 hr kind Sz cc ww dd σ _ T0 t0 hB0 hB
    (restr_modr k kind Sz cc ww dd σ B l r N ((m + r * B'') * L) idx hi hN hf)

end LibAccGTComp

#print axioms LibAccGTComp.andL_congr
#print axioms LibAccGTComp.mix_comp
#print axioms LibAccGTComp.restr_modr
#print axioms LibAccGTComp.full_exp
