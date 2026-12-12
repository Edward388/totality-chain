/-
  ym/WRefl2 — T45C-g5 step 6a-4: the Wilson sum of stmt/clay/WilsonG is invariant under the two-sided torus time
  reflection θ' (ThetaInv.ρL2):
      W(ρL2 ρ) = W(ρ).
  The time-like parts at mirror times a, b (a + b + 1 = 2H) and the space-like parts at mirror times a, b (a + b = 2H)
  are exchanged in both directions (ym/LatPlaq2), and the sums over the times are reindexed (RevSum).
    Tv2_lo, Tv2_hi, Sv2_lo, Sv2_hi, Sv2_plane   the parts at mirror times
    sumT2, sumS2                                 the reindexed sums
    W_refl2                                      the statement above
  Lean 4 core only, no axioms.
-/
import ym.WSplit
import ym.LatPlaq2

namespace WRefl2

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem PlaqEv SiteSum SitePlaq TorusSh WSplit ThetaInv

theorem Tv2_lo (N H : Nat) (ρ : Nat → Q) (a b : Nat) (ha : a < H) (e : a + b + 1 = 2 * H) :
    Tv N H (ρL2 N H ρ) a = Tv N H ρ b := by
  unfold Tv
  refine S3_ext H _ _ (fun c1 c2 c3 h1 h2 h3 => ?_)
  unfold TP
  rw [ev3, ev3]
  unfold Tq
  rw [LatPlaq2.time_lo N H ρ a b ha e c1 c2 c3 (nxt H c1) c2 c3 1 h1 h2 h3 (nx H c1 h1) h2 h3 (by decide) (by decide),
    LatPlaq2.time_lo N H ρ a b ha e c1 c2 c3 c1 (nxt H c2) c3 2 h1 h2 h3 h1 (nx H c2 h2) h3 (by decide) (by decide),
    LatPlaq2.time_lo N H ρ a b ha e c1 c2 c3 c1 c2 (nxt H c3) 3 h1 h2 h3 h1 h2 (nx H c3 h3) (by decide) (by decide)]

theorem Tv2_hi (N H : Nat) (ρ : Nat → Q) (a b : Nat) (ha : a < H) (e : a + b + 1 = 2 * H) :
    Tv N H (ρL2 N H ρ) b = Tv N H ρ a := by
  unfold Tv
  refine S3_ext H _ _ (fun c1 c2 c3 h1 h2 h3 => ?_)
  unfold TP
  rw [ev3, ev3]
  unfold Tq
  rw [LatPlaq2.time_hi N H ρ a b ha e c1 c2 c3 (nxt H c1) c2 c3 1 h1 h2 h3 (nx H c1 h1) h2 h3 (by decide) (by decide),
    LatPlaq2.time_hi N H ρ a b ha e c1 c2 c3 c1 (nxt H c2) c3 2 h1 h2 h3 h1 (nx H c2 h2) h3 (by decide) (by decide),
    LatPlaq2.time_hi N H ρ a b ha e c1 c2 c3 c1 c2 (nxt H c3) 3 h1 h2 h3 h1 h2 (nx H c3 h3) (by decide) (by decide)]

theorem Sv2_lo (N H : Nat) (ρ : Nat → Q) (a b : Nat) (h0 : 0 < a) (ha : a < H) (e : a + b = 2 * H) :
    Sv N H (ρL2 N H ρ) a = Sv N H ρ b := by
  unfold Sv
  refine S3_ext H _ _ (fun c1 c2 c3 h1 h2 h3 => ?_)
  unfold SP
  rw [ev3, ev3]
  unfold Sq
  rw [LatPlaq2.space_lo N H ρ a b h0 ha e 1 2 (by decide) (by decide) (by decide) (by decide) c1 c2 c3 (nxt H c1) c2 c3
      c1 (nxt H c2) c3 h1 h2 h3 (nx H c1 h1) h2 h3 h1 (nx H c2 h2) h3,
    LatPlaq2.space_lo N H ρ a b h0 ha e 1 3 (by decide) (by decide) (by decide) (by decide) c1 c2 c3 (nxt H c1) c2 c3
      c1 c2 (nxt H c3) h1 h2 h3 (nx H c1 h1) h2 h3 h1 h2 (nx H c3 h3),
    LatPlaq2.space_lo N H ρ a b h0 ha e 2 3 (by decide) (by decide) (by decide) (by decide) c1 c2 c3 c1 (nxt H c2) c3
      c1 c2 (nxt H c3) h1 h2 h3 h1 (nx H c2 h2) h3 h1 h2 (nx H c3 h3)]

theorem Sv2_hi (N H : Nat) (ρ : Nat → Q) (a b : Nat) (h0 : 0 < a) (ha : a < H) (e : a + b = 2 * H) :
    Sv N H (ρL2 N H ρ) b = Sv N H ρ a := by
  unfold Sv
  refine S3_ext H _ _ (fun c1 c2 c3 h1 h2 h3 => ?_)
  unfold SP
  rw [ev3, ev3]
  unfold Sq
  rw [LatPlaq2.space_hi N H ρ a b h0 ha e 1 2 (by decide) (by decide) (by decide) (by decide) c1 c2 c3 (nxt H c1) c2 c3
      c1 (nxt H c2) c3 h1 h2 h3 (nx H c1 h1) h2 h3 h1 (nx H c2 h2) h3,
    LatPlaq2.space_hi N H ρ a b h0 ha e 1 3 (by decide) (by decide) (by decide) (by decide) c1 c2 c3 (nxt H c1) c2 c3
      c1 c2 (nxt H c3) h1 h2 h3 (nx H c1 h1) h2 h3 h1 h2 (nx H c3 h3),
    LatPlaq2.space_hi N H ρ a b h0 ha e 2 3 (by decide) (by decide) (by decide) (by decide) c1 c2 c3 c1 (nxt H c2) c3
      c1 c2 (nxt H c3) h1 h2 h3 h1 (nx H c2 h2) h3 h1 h2 (nx H c3 h3)]

theorem Sv2_plane (N H : Nat) (ρ : Nat → Q) (a : Nat) (ha : a = 0 ∨ a = H) : Sv N H (ρL2 N H ρ) a = Sv N H ρ a := by
  unfold Sv
  refine S3_ext H _ _ (fun c1 c2 c3 h1 h2 h3 => ?_)
  unfold SP
  rw [ev3, ev3]
  unfold Sq
  rw [LatPlaq2.plane N H ρ a ha 1 2 (by decide) (by decide) (by decide) (by decide) c1 c2 c3 (nxt H c1) c2 c3
      c1 (nxt H c2) c3 h1 h2 h3 (nx H c1 h1) h2 h3 h1 (nx H c2 h2) h3,
    LatPlaq2.plane N H ρ a ha 1 3 (by decide) (by decide) (by decide) (by decide) c1 c2 c3 (nxt H c1) c2 c3
      c1 c2 (nxt H c3) h1 h2 h3 (nx H c1 h1) h2 h3 h1 h2 (nx H c3 h3),
    LatPlaq2.plane N H ρ a ha 2 3 (by decide) (by decide) (by decide) (by decide) c1 c2 c3 c1 (nxt H c2) c3
      c1 c2 (nxt H c3) h1 h2 h3 h1 (nx H c2 h2) h3 h1 h2 (nx H c3 h3)]

/-- the time-like parts, summed over the times -/
theorem sumT2 (N H : Nat) (ρ : Nat → Q) :
    ExpProdE.sumR ratR (Tv N H (ρL2 N H ρ)) (2 * H) = ExpProdE.sumR ratR (Tv N H ρ) (2 * H) := by
  refine RevSum.sumR_rev (2 * H) _ _ (fun k m e => ?_)
  cases Nat.lt_or_ge k H with
  | inl hk => exact Tv2_lo N H ρ k m hk e
  | inr hk =>
    have hm : m < H := by
      cases Nat.lt_or_ge m H with
      | inl hm' => exact hm'
      | inr hm' =>
        have h1 : H + H + 1 ≤ k + m + 1 := Nat.add_le_add_right (Nat.add_le_add hk hm') 1
        rw [e, show 2 * H = H + H by lib_nat] at h1
        exact absurd h1 (Nat.not_succ_le_self _)
    exact Tv2_hi N H ρ m k hm ((show m + k + 1 = k + m + 1 by lib_nat).trans e)

/-- the space-like parts, summed over the times -/
theorem sumS2 (N H : Nat) (ρ : Nat → Q) :
    ExpProdE.sumR ratR (Sv N H (ρL2 N H ρ)) (2 * H) = ExpProdE.sumR ratR (Sv N H ρ) (2 * H) := by
  refine RevSum.sumR_mir H _ _ (Sv2_plane N H ρ 0 (Or.inl rfl)) (fun a b h0 hb0 e => ?_)
  cases Nat.lt_or_ge a H with
  | inl ha => exact Sv2_lo N H ρ a b h0 ha e
  | inr ha =>
    cases Nat.lt_or_ge H a with
    | inl ha' =>
      have hb : b < H := by
        cases Nat.lt_or_ge b H with
        | inl hb => exact hb
        | inr hb =>
          have h1 : H + H < a + b := Nat.lt_of_lt_of_le (Nat.add_lt_add_right ha' H) (Nat.add_le_add_left hb a)
          rw [e, show 2 * H = H + H by lib_nat] at h1
          exact absurd h1 (Nat.lt_irrefl _)
      exact Sv2_hi N H ρ b a hb0 hb ((show b + a = a + b by lib_nat).trans e)
    | inr ha' =>
      have eaH : a = H := Nat.le_antisymm ha' ha
      have ebH : b = H := TorusIdx.add_right_cancel' H ((show b + H = a + b by rw [eaH]; lib_nat).trans
        (e.trans (by lib_nat)))
      rw [eaH, ebH]
      exact Sv2_plane N H ρ H (Or.inr rfl)

/-- **the Wilson sum is invariant under the two-sided reflection** -/
theorem W_refl2 (G : GG) (H : Nat) (ρ : Nat → Q) :
    evP (ρL2 G.N H ρ) (wilsonSumG G H) = evP ρ (wilsonSumG G H) := by
  rw [ev_W, ev_W, ExpProdE.sumR_add, ExpProdE.sumR_add, sumT2, sumS2]

end WRefl2

#print axioms WRefl2.Tv2_lo
#print axioms WRefl2.Tv2_hi
#print axioms WRefl2.Sv2_lo
#print axioms WRefl2.Sv2_hi
#print axioms WRefl2.Sv2_plane
#print axioms WRefl2.sumT2
#print axioms WRefl2.sumS2
#print axioms WRefl2.W_refl2
