/-
  lib/acc/AccGTMixD.lean — T46 shared library, P vs NP cell 5' (round 1649, MixLB route (f3), step 2): circuits whose
  layers are each MOD_p gates (kind 0), bounded fan-in AND gates (kind 1) or NOT gates (other kinds), over bottom
  gates h j (residue mod m of a linear form). mix_rep: layer l is a RepU with Tm l terms over tm l forms
  (AccGTLayer.layer_rep, AccGTAnd.and_rep, AccGTAnd.not_rep; repU_congr moves a representation along pointwise equal
  gates). mix_exp: if the top gate computes MOD_r on (m + r B'') p^j variables (r | B'', r not dividing m p^j) and
  m^(tm l) (m - 1) < m + r B'', then (D - 1)^L Tm l >= D^L (L = p^j, D = cB (m + r B'') m): exponential in L for
  fixed depth, prime p, fan-ins and m (composite m allowed). OR gates are NOT AND NOT. Lean 4 core only, proofs by
  hand, no axioms.
-/
import lib.acc.AccGTDepth
import lib.acc.AccGTAnd

namespace LibAccGTMixD
open LibMod LibAccGTClust LibAccGTGlue LibAccGTLayer LibAccGTAnd

/-- the mixed circuit. -/
def mixC (k m N : Nat) (kind : Nat → Nat) (Sz : Nat → Nat) (cc : Nat → Nat → Nat) (ww : Nat → Nat → Nat → Nat)
    (dd : Nat → Nat) (σ : Nat → Nat → Nat → Nat) (h : Nat → Nat → Bool) (b : Nat → Nat → Nat) :
    Nat → Nat → (Nat → Bool) → Bool
  | 0, j, x => h j (md m (linF (b j) x N))
  | l + 1, u, x => cond (Nat.beq (kind l) 0) (layF k (Sz l) (cc l) (ww l) (mixC k m N kind Sz cc ww dd σ h b l) u x)
      (cond (Nat.beq (kind l) 1) (andG (dd l) (σ l) (mixC k m N kind Sz cc ww dd σ h b l) u x)
        (notG (mixC k m N kind Sz cc ww dd σ h b l) u x))

/-- number of terms at layer l. -/
def Tm (k : Nat) (kind : Nat → Nat) (Sz dd : Nat → Nat) : Nat → Nat
  | 0 => 1
  | l + 1 => cond (Nat.beq (kind l) 0) ((Tm k kind Sz dd l * Sz l + 1) ^ k + 1)
      (cond (Nat.beq (kind l) 1) (Tm k kind Sz dd l ^ dd l) (Tm k kind Sz dd l + 1))

/-- number of forms per term at layer l. -/
def tm (k : Nat) (kind : Nat → Nat) (dd : Nat → Nat) : Nat → Nat
  | 0 => 1
  | l + 1 => cond (Nat.beq (kind l) 0) (k * tm k kind dd l) (cond (Nat.beq (kind l) 1) (dd l * tm k kind dd l) (tm k kind dd l))

theorem repU_congr (k m N T t : Nat) (F G : Nat → (Nat → Bool) → Bool) (e : ∀ u x, G u x = F u x)
    (h : RepU k m N T t F) : RepU k m N T t G :=
  match h with
  | ⟨g, a, K, hg⟩ => ⟨g, a, K, fun j x => by rw [e j x]; exact hg j x⟩

/-- **every layer of a mixed circuit is a RepU.** -/
theorem mix_rep (k : Nat) (hk : 1 ≤ k) (hp : LibZp.Prime1 k) (m N : Nat) (kind : Nat → Nat) (Sz : Nat → Nat)
    (cc : Nat → Nat → Nat) (ww : Nat → Nat → Nat → Nat) (dd : Nat → Nat) (σ : Nat → Nat → Nat → Nat)
    (h : Nat → Nat → Bool) (b : Nat → Nat → Nat) :
    ∀ l, RepU k m N (Tm k kind Sz dd l) (tm k kind dd l) (mixC k m N kind Sz cc ww dd σ h b l)
  | 0 => LibAccGTDepth.bottom_rep k m N h b
  | l + 1 => by
    have ih := mix_rep k hk hp m N kind Sz cc ww dd σ h b l
    show RepU k m N (cond (Nat.beq (kind l) 0) ((Tm k kind Sz dd l * Sz l + 1) ^ k + 1)
        (cond (Nat.beq (kind l) 1) (Tm k kind Sz dd l ^ dd l) (Tm k kind Sz dd l + 1)))
      (cond (Nat.beq (kind l) 0) (k * tm k kind dd l) (cond (Nat.beq (kind l) 1) (dd l * tm k kind dd l) (tm k kind dd l)))
      (mixC k m N kind Sz cc ww dd σ h b (l + 1))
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

/-- **mixed MOD_p / AND_d / NOT circuits over MOD_m gates need exponentially many terms for MOD_r.** -/
theorem mix_exp (k : Nat) (hk : 1 ≤ k) (hp : LibZp.Prime1 k) (m : Nat) (hm : 1 ≤ m) (B'' j L r l : Nat)
    (hL : (k + 1) ^ j = L) (hr0 : 0 < r) (hr : md r (m * L) ≠ 0) (kind : Nat → Nat) (Sz : Nat → Nat)
    (cc : Nat → Nat → Nat) (ww : Nat → Nat → Nat → Nat) (dd : Nat → Nat) (σ : Nat → Nat → Nat → Nat)
    (h : Nat → Nat → Bool) (b : Nat → Nat → Nat)
    (hB : m ^ tm k kind dd l * (m - 1) < m + r * B'')
    (hf : ∀ x : Nat → Bool, mixC k m ((m + r * B'') * L) kind Sz cc ww dd σ h b l 0 x =
      Nat.beq (md r (linF (fun _ => 1) x ((m + r * B'') * L))) 0) :
    ¬ ((LibAccGTBlock.cB (m + r * B'') m - 1) ^ L * Tm k kind Sz dd l < LibAccGTBlock.cB (m + r * B'') m ^ L) := by
  obtain ⟨g, a, K, hg⟩ := mix_rep k hk hp m ((m + r * B'') * L) kind Sz cc ww dd σ h b l
  refine LibAccGTSym.modr_size_exp k hp hk m hm (tm k kind dd l) (Tm k kind Sz dd l) B'' j L r hL hr0 hr hB
    (a 0) (g 0) (K 0) (fun x => ?_)
  rw [← hg 0 x, hf x, bv_cast]
  rfl

end LibAccGTMixD

#print axioms LibAccGTMixD.repU_congr
#print axioms LibAccGTMixD.mix_rep
#print axioms LibAccGTMixD.mix_exp
