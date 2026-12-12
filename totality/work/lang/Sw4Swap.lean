/-
  lang/Sw4Swap — T51 / G4 (b1) at all n, (sw4 s2) the double count: **for n = N + 1, 11 ∤ n, k ∈ {1, 2} (k = 2 only for
  odd n):
    #{w ∈ box4 (Bw N) : N w₁ + N w₂ = k n} = Σ_{g ∈ box11 n} Σ_{x ∈ dp n} Σ_{a, b ∈ rg x₂} tt(g, x, a, b) · #{v : val v}**
  (Bw N = 24 n): sum the pointwise identity lang/Sw4Point.point over w, move Σ_w inside (sumK_swap five times), and
  Σ_w δ(w, phi v) = 1 whenever tt · val ≠ 0, because then N(phi v)₁ + N(phi v)₂ = k n puts phi v in the box.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.Sw4Point
import lib.RingTac
import lib.IntRing

namespace Sw4Swap

open FTAChain DetChain YMChain FiniteRecChain BijCount RangeSplit Sw4Defs Sw4Point
open Euc11 (en nrm)

local notation "Z" => LibInt.intR

def Bw (N : Nat) : Nat := 12 * (2 * (N + 1))

/-- the lattice side Σ_{g, x, a, b} tt · #{v ∈ box4 (Bv N) : val v}. -/
def Lsum (N : Nat) (k : Int) : Int :=
  sumK Z (fun (g : Int × Int) => sumK Z (fun (x : Nat × Nat) => sumK Z (fun (a : Nat) => sumK Z (fun (b : Nat) =>
    (Z).mul (tt (N + 1) g x a b) (sumK Z (fun (v : P4) => val k x.2 a b v) (box4 (Sw4Bound.Bv N)))) (rg x.2)) (rg x.2))
    (ConvMult.dp (N + 1))) (HeckeMult11.box11 (N + 1))

theorem nrm_le (z1 z2 : Int × Int) (K : Nat) (h : en z1 + en z2 = Int.ofNat K) : nrm z1 ≤ K ∧ nrm z2 ≤ K := by
  rw [← Euc11.nrm_cast z1, ← Euc11.nrm_cast z2] at h
  have h' : nrm z1 + nrm z2 = K := Int.ofNat.inj h
  exact ⟨VBound.le_sum (nrm z2) (nrm z1) K (h'.symm.trans (Nat.add_comm _ _)), VBound.le_sum (nrm z1) (nrm z2) K h'.symm⟩

theorem in_bw (N kk : Nat) (hk : kk = 1 ∨ kk = 2) (z : P4) (h : en z.1 + en z.2 = Int.ofNat kk * Int.ofNat (N + 1)) :
    inB (Bw N) z := by
  have h' : en z.1 + en z.2 = Int.ofNat (kk * (N + 1)) := h
  have hb := nrm_le z.1 z.2 _ h'
  have hK : kk * (N + 1) ≤ 2 * (N + 1) := Nat.mul_le_mul_right (N + 1) (by
    cases hk with
    | inl e => rw [e]; exact Nat.le_succ 1
    | inr e => rw [e]; exact Nat.le_refl 2)
  have c1 := VBound.coord z.1 _ (Nat.le_trans hb.1 hK)
  have c2 := VBound.coord z.2 _ (Nat.le_trans hb.2 hK)
  exact ⟨c1.1, c1.2, c2.1, c2.2⟩

/-- **Σ_w term = tt · val.** -/
theorem sum_w (N kk : Nat) (hk : kk = 1 ∨ kk = 2) (g : Int × Int) (x : Nat × Nat) (a b : Nat) (v : P4) :
    sumK Z (fun (w : P4) => term (N + 1) (Int.ofNat kk) w g x a b v) (box4 (Bw N))
      = (Z).mul (tt (N + 1) g x a b) (val (Int.ofNat kk) x.2 a b v) := by
  have e : ∀ w, term (N + 1) (Int.ofNat kk) w g x a b v
      = (Z).mul ((Z).mul (tt (N + 1) g x a b) (val (Int.ofNat kk) x.2 a b v)) (delta Z w (phi g x.2 a b v)) :=
    fun (w : P4) => by unfold term; lib_ring
  rw [sumK_ext Z _ _ e _, ← mul_sumK Z]
  by_cases hz : (Z).mul (tt (N + 1) g x a b) (val (Int.ofNat kk) x.2 a b v) = (Z).zero
  · rw [hz]; lib_ring
  · have hd : delta Z (phi g x.2 a b v) (phi g x.2 a b v) = (Z).one := ite_pos' _ _ rfl
    have ht : ¬ term (N + 1) (Int.ofNat kk) (phi g x.2 a b v) g x a b v = (Z).zero := by
      rw [e, hd]
      intro h0
      apply hz
      rw [← h0]
      lib_ring
    have hC := term_ne _ _ _ _ _ _ _ _ ht
    have hv := cond_val N _ _ g x a b v hC
    rw [count_box4 _ _ (in_bw N kk hk _ hv)]
    lib_ring

/-- **#{w : N w₁ + N w₂ = k n} = Σ_{g, x, a, b, v} tt · val.** -/
theorem swap_all (N kk : Nat) (hk : KOk N kk) (h11 : ∀ j : Int, Int.ofNat (N + 1) ≠ 11 * j) :
    sumK Z (ListCount.ind (fun w : P4 => en w.1 + en w.2) (Int.ofNat kk * Int.ofNat (N + 1))) (box4 (Bw N))
      = Lsum N (Int.ofNat kk) := by
  refine (sumK_ext Z _ _ (fun (w : P4) => (point N kk hk h11 w).symm) _).trans ?_
  unfold F Lsum
  calc sumK Z (fun (w : P4) => sumK Z (fun (g : Int × Int) => sumK Z (fun (x : Nat × Nat) => sumK Z (fun (a : Nat) => sumK Z (fun (b : Nat) =>
          sumK Z (fun (v : P4) => term (N + 1) (Int.ofNat kk) w g x a b v) (box4 (Sw4Bound.Bv N))) (rg x.2)) (rg x.2)) (ConvMult.dp (N + 1))) (HeckeMult11.box11 (N + 1))) (box4 (Bw N))
      = sumK Z (fun (g : Int × Int) => sumK Z (fun (w : P4) => sumK Z (fun (x : Nat × Nat) => sumK Z (fun (a : Nat) => sumK Z (fun (b : Nat) =>
          sumK Z (fun (v : P4) => term (N + 1) (Int.ofNat kk) w g x a b v) (box4 (Sw4Bound.Bv N))) (rg x.2)) (rg x.2)) (ConvMult.dp (N + 1))) (box4 (Bw N))) (HeckeMult11.box11 (N + 1)) :=
        sumK_swap Z (fun (w : P4) (g : Int × Int) => sumK Z (fun (x : Nat × Nat) => sumK Z (fun (a : Nat) => sumK Z (fun (b : Nat) =>
          sumK Z (fun (v : P4) => term (N + 1) (Int.ofNat kk) w g x a b v) (box4 (Sw4Bound.Bv N))) (rg x.2)) (rg x.2)) (ConvMult.dp (N + 1))) _ _
    _ = sumK Z (fun (g : Int × Int) => sumK Z (fun (x : Nat × Nat) => sumK Z (fun (w : P4) => sumK Z (fun (a : Nat) => sumK Z (fun (b : Nat) =>
          sumK Z (fun (v : P4) => term (N + 1) (Int.ofNat kk) w g x a b v) (box4 (Sw4Bound.Bv N))) (rg x.2)) (rg x.2)) (box4 (Bw N))) (ConvMult.dp (N + 1))) (HeckeMult11.box11 (N + 1)) :=
        sumK_ext Z _ _ (fun (g : Int × Int) => sumK_swap Z (fun (w : P4) (x : Nat × Nat) => sumK Z (fun (a : Nat) => sumK Z (fun (b : Nat) =>
          sumK Z (fun (v : P4) => term (N + 1) (Int.ofNat kk) w g x a b v) (box4 (Sw4Bound.Bv N))) (rg x.2)) (rg x.2)) _ _) _
    _ = sumK Z (fun (g : Int × Int) => sumK Z (fun (x : Nat × Nat) => sumK Z (fun (a : Nat) => sumK Z (fun (w : P4) => sumK Z (fun (b : Nat) =>
          sumK Z (fun (v : P4) => term (N + 1) (Int.ofNat kk) w g x a b v) (box4 (Sw4Bound.Bv N))) (rg x.2)) (box4 (Bw N))) (rg x.2)) (ConvMult.dp (N + 1))) (HeckeMult11.box11 (N + 1)) :=
        sumK_ext Z _ _ (fun (g : Int × Int) => sumK_ext Z _ _ (fun (x : Nat × Nat) => sumK_swap Z (fun (w : P4) (a : Nat) => sumK Z (fun (b : Nat) =>
          sumK Z (fun (v : P4) => term (N + 1) (Int.ofNat kk) w g x a b v) (box4 (Sw4Bound.Bv N))) (rg x.2)) _ _) _) _
    _ = sumK Z (fun (g : Int × Int) => sumK Z (fun (x : Nat × Nat) => sumK Z (fun (a : Nat) => sumK Z (fun (b : Nat) => sumK Z (fun (w : P4) =>
          sumK Z (fun (v : P4) => term (N + 1) (Int.ofNat kk) w g x a b v) (box4 (Sw4Bound.Bv N))) (box4 (Bw N))) (rg x.2)) (rg x.2)) (ConvMult.dp (N + 1))) (HeckeMult11.box11 (N + 1)) :=
        sumK_ext Z _ _ (fun (g : Int × Int) => sumK_ext Z _ _ (fun (x : Nat × Nat) => sumK_ext Z _ _ (fun (a : Nat) =>
          sumK_swap Z (fun (w : P4) (b : Nat) => sumK Z (fun (v : P4) => term (N + 1) (Int.ofNat kk) w g x a b v) (box4 (Sw4Bound.Bv N))) _ _) _) _) _
    _ = sumK Z (fun (g : Int × Int) => sumK Z (fun (x : Nat × Nat) => sumK Z (fun (a : Nat) => sumK Z (fun (b : Nat) => sumK Z (fun (v : P4) =>
          sumK Z (fun (w : P4) => term (N + 1) (Int.ofNat kk) w g x a b v) (box4 (Bw N))) (box4 (Sw4Bound.Bv N))) (rg x.2)) (rg x.2)) (ConvMult.dp (N + 1))) (HeckeMult11.box11 (N + 1)) :=
        sumK_ext Z _ _ (fun (g : Int × Int) => sumK_ext Z _ _ (fun (x : Nat × Nat) => sumK_ext Z _ _ (fun (a : Nat) => sumK_ext Z _ _ (fun (b : Nat) =>
          sumK_swap Z (fun (w : P4) (v : P4) => term (N + 1) (Int.ofNat kk) w g x a b v) _ _) _) _) _) _
    _ = sumK Z (fun (g : Int × Int) => sumK Z (fun (x : Nat × Nat) => sumK Z (fun (a : Nat) => sumK Z (fun (b : Nat) =>
          (Z).mul (tt (N + 1) g x a b) (sumK Z (fun (v : P4) => val (Int.ofNat kk) x.2 a b v) (box4 (Sw4Bound.Bv N)))) (rg x.2)) (rg x.2))
          (ConvMult.dp (N + 1))) (HeckeMult11.box11 (N + 1)) :=
        sumK_ext Z _ _ (fun (g : Int × Int) => sumK_ext Z _ _ (fun (x : Nat × Nat) => sumK_ext Z _ _ (fun (a : Nat) => sumK_ext Z _ _ (fun (b : Nat) =>
          (sumK_ext Z _ _ (fun (v : P4) => sum_w N kk (k12 N kk hk) g x a b v) (box4 (Sw4Bound.Bv N))).trans
            (mul_sumK Z (tt (N + 1) g x a b) (fun (v : P4) => val (Int.ofNat kk) x.2 a b v) (box4 (Sw4Bound.Bv N))).symm) _) _) _) _

end Sw4Swap

#print axioms Sw4Swap.Bw
#print axioms Sw4Swap.Lsum
#print axioms Sw4Swap.nrm_le
#print axioms Sw4Swap.in_bw
#print axioms Sw4Swap.sum_w
#print axioms Sw4Swap.swap_all
