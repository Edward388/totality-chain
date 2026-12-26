/-
  T330 piece 2796. found/Pnp2796 -- W53s attack (b5), step b5-6: every block is touched by many gates mod 6.
  The front-block statement of Pnp2794 holds for every block [s, s + 10 (B + 1)) with 10 (B + 1) <= s that fits in the
  inputs: if at most B gates of the normalized list touch it mod 6, cntW_any (Pnp2778) gives a count-preserving
  witness and sep_crt refutes separation (sep_any6). So in a separating list every such block is touched by more
  than B gates mod 6 (touch6_any); with the front block (touch6_lower) this covers all aligned blocks.
    * sep_any6, touch6_any.
  CIC dependence: none.
-/
import found.Pnp2794
namespace Found.Pnp2796
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2579 (Gate)
open Found.Pnp2589 (cnt)
open Found.Pnp2678 (Per Sep)
open Found.Pnp2792 (nrm)

theorem sep_any6 (B j s : Nat) (hs : 10 * (B + 1) ≤ s) (hn : s + 10 * (B + 1) ≤ 10 * (B + 1) + j) (gs : List Gate) (hp : Per gs)
    (hl : (Found.Pnp2772.liveL (10 * (B + 1)) ((gs.map nrm).map (Found.Pnp2778.shG s))).length ≤ B) :
    Not (Sep (10 * (B + 1) + j) gs) := by
  intro hsep
  obtain ⟨x, i, hi, h0, h2, h3⟩ := Found.Pnp2778.cntW_any (10 * (B + 1)) j B s (Found.Pnp2782.cntW_lin _ B (Nat.le_refl _))
    hs hn (gs.map nrm) (Found.Pnp2792.per_norm gs hp) hl
  rw [Found.Pnp2792.cnt_norm _ x gs hp, Found.Pnp2792.cnt_norm _ _ gs hp] at h2 h3
  exact Found.Pnp2698.sep_crt _ gs x i hi h0 h2 h3 hsep

theorem touch6_any (B j s : Nat) (hs : 10 * (B + 1) ≤ s) (hn : s + 10 * (B + 1) ≤ 10 * (B + 1) + j) (gs : List Gate) (hp : Per gs)
    (hsep : Sep (10 * (B + 1) + j) gs) :
    B < (Found.Pnp2772.liveL (10 * (B + 1)) ((gs.map nrm).map (Found.Pnp2778.shG s))).length := by
  cases Nat.lt_or_ge B (Found.Pnp2772.liveL (10 * (B + 1)) ((gs.map nrm).map (Found.Pnp2778.shG s))).length with
  | inl h => exact h
  | inr h => exact absurd hsep (sep_any6 B j s hs hn gs hp h)

end Found.Pnp2796

#print axioms Found.Pnp2796.sep_any6
#print axioms Found.Pnp2796.touch6_any
