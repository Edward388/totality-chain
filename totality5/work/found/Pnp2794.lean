/-
  T330 piece 2794. found/Pnp2794 -- W53s attack (b5), step b5-5: few gates touching a block mod 6.
  If at most B gates of a separating period-6 list touch the first block of 10 (B + 1) inputs mod 6 (counted on the
  normalized list, Pnp2792), the list cannot separate AND (sep_block6): cntW_lin gives CntW for the block, cntW_block
  (Pnp2774) extends the witness to all inputs, cnt_norm brings the counts back and sep_crt (Pnp2698) refutes Sep.
  So in every separating list more than B gates touch the first 10 (B + 1) inputs mod 6 (touch6_lower).
    * sep_block6, touch6_lower.
  CIC dependence: none.
-/
import found.Pnp2792
namespace Found.Pnp2794
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2579 (Gate)
open Found.Pnp2589 (cnt)
open Found.Pnp2678 (Per Sep)
open Found.Pnp2792 (nrm)

/-- **Few gates touching a block mod 6 break separation.** -/
theorem sep_block6 (B j : Nat) (gs : List Gate) (hp : Per gs)
    (hl : (Found.Pnp2772.liveL (10 * (B + 1)) (gs.map nrm)).length ≤ B) : Not (Sep (10 * (B + 1) + j) gs) := by
  intro hs
  obtain ⟨x, i, hi, h0, h2, h3⟩ := Found.Pnp2774.cntW_block (10 * (B + 1)) j B (Found.Pnp2782.cntW_lin _ B (Nat.le_refl _))
    (gs.map nrm) (Found.Pnp2792.per_norm gs hp) hl
  rw [Found.Pnp2792.cnt_norm _ x gs hp, Found.Pnp2792.cnt_norm _ _ gs hp] at h2 h3
  exact Found.Pnp2698.sep_crt _ gs x i hi h0 h2 h3 hs

theorem touch6_lower (B j : Nat) (gs : List Gate) (hp : Per gs) (hs : Sep (10 * (B + 1) + j) gs) :
    B < (Found.Pnp2772.liveL (10 * (B + 1)) (gs.map nrm)).length := by
  cases Nat.lt_or_ge B (Found.Pnp2772.liveL (10 * (B + 1)) (gs.map nrm)).length with
  | inl h => exact h
  | inr h => exact absurd hs (sep_block6 B j gs hp h)

end Found.Pnp2794

#print axioms Found.Pnp2794.sep_block6
#print axioms Found.Pnp2794.touch6_lower
