/-
  lib/acc/AccGipCube.lean — T46 shared library, P vs NP cell 5' (round 1566, route F1 step 1). The cube identity of
  generalized inner product. xs g m t is the XOR of g over the 2^m corners obtained by changing the first m
  coordinates of t (upd of AccNofCube). For a product andP b m s of one Boolean per coordinate, the corner XOR is the
  product of the differences (cube_and). For GIP_{K+1} on r rows with block j = bit j of each row, the corner
  input sel picks block j from x0 or x1, and the XOR of GIP over all 2^(K+1) corners is the GIP of the differences:
  gipD, the parity over rows of the AND of x0 xor x1 on the row (cube_gip). This is the per-cube quantity in the
  Babai–Nisan–Szegedy argument. Reuses upd, sel, beq_self (AccNofCube), md_pos (AccGipW5).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNofCube
import lib.acc.AccGipW5
namespace LibAccGipCube
set_option autoImplicit false
open LibMod (md)
open LibAccNofCube (upd sel beq_self)
open LibAccGipW5 (gip rowA md_pos)

/-- XOR over the 2^m corners that change coordinates below m. -/
def xs (g : (Nat → Bool) → Bool) : Nat → (Nat → Bool) → Bool
  | 0, s => g s
  | m + 1, s => xor (xs g m (upd s m false)) (xs g m (upd s m true))

theorem upd_ne (s : Nat → Bool) (m : Nat) (v : Bool) (i : Nat) (h : i ≠ m) : upd s m v i = s i := by
  unfold upd
  cases e : Nat.beq i m with
  | true => exact absurd (Nat.eq_of_beq_eq_true e) h
  | false => rfl

theorem upd_eq (s : Nat → Bool) (m : Nat) (v : Bool) : upd s m v m = v := by
  unfold upd; rw [beq_self]; rfl

theorem xs_congr (g g' : (Nat → Bool) → Bool) : ∀ m t,
    (∀ s, (∀ i, m ≤ i → s i = t i) → g s = g' s) → xs g m t = xs g' m t
  | 0, t, h => h t (fun _ _ => rfl)
  | m + 1, t, h => by
    have hv : ∀ v, xs g m (upd t m v) = xs g' m (upd t m v) := fun v =>
      xs_congr g g' m (upd t m v) (fun s hs => h s (fun i hi => by
        rw [hs i (Nat.le_of_succ_le hi), upd_ne t m v i (fun e => Nat.not_succ_le_self m (e ▸ hi))]))
    show xor (xs g m (upd t m false)) (xs g m (upd t m true)) = xor (xs g' m (upd t m false)) (xs g' m (upd t m true))
    rw [hv false, hv true]

theorem xs_and (G : (Nat → Bool) → Bool) (C : Bool) : ∀ m t, xs (fun s => G s && C) m t = (xs G m t && C)
  | 0, _ => rfl
  | m + 1, t => by
    show xor (xs (fun s => G s && C) m (upd t m false)) (xs (fun s => G s && C) m (upd t m true)) = _
    rw [xs_and G C m, xs_and G C m]
    show _ = (xor (xs G m (upd t m false)) (xs G m (upd t m true)) && C)
    cases xs G m (upd t m false) <;> cases xs G m (upd t m true) <;> cases C <;> rfl

theorem xs_xor (G H : (Nat → Bool) → Bool) : ∀ m t, xs (fun s => xor (G s) (H s)) m t = xor (xs G m t) (xs H m t)
  | 0, _ => rfl
  | m + 1, t => by
    show xor (xs (fun s => xor (G s) (H s)) m (upd t m false)) (xs (fun s => xor (G s) (H s)) m (upd t m true)) = _
    rw [xs_xor G H m, xs_xor G H m]
    show _ = xor (xor (xs G m (upd t m false)) (xs G m (upd t m true))) (xor (xs H m (upd t m false)) (xs H m (upd t m true)))
    cases xs G m (upd t m false) <;> cases xs G m (upd t m true) <;>
      cases xs H m (upd t m false) <;> cases xs H m (upd t m true) <;> rfl

theorem xs_false : ∀ m t, xs (fun _ => false) m t = false
  | 0, _ => rfl
  | m + 1, t => by
    show xor (xs (fun _ => false) m (upd t m false)) (xs (fun _ => false) m (upd t m true)) = false
    rw [xs_false m, xs_false m]; rfl

/-- one Boolean per coordinate, multiplied. -/
def andP (b : Nat → Bool → Bool) : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | m + 1, s => andP b m s && b m (s m)

/-- the product of the differences. -/
def andD (b : Nat → Bool → Bool) : Nat → Bool
  | 0 => true
  | m + 1 => andD b m && xor (b m false) (b m true)

/-- **cube_and**: the corner XOR of a product is the product of the differences. -/
theorem cube_and (b : Nat → Bool → Bool) : ∀ m t, xs (andP b m) m t = andD b m
  | 0, _ => rfl
  | m + 1, t => by
    have hv : ∀ v, xs (andP b (m + 1)) m (upd t m v) = (andD b m && b m v) := fun v => by
      rw [xs_congr (andP b (m + 1)) (fun s => andP b m s && b m v) m (upd t m v) (fun s hs => by
        show (andP b m s && b m (s m)) = _
        rw [hs m (Nat.le_refl m), upd_eq]), xs_and, cube_and b m]
    show xor (xs (andP b (m + 1)) m (upd t m false)) (xs (andP b (m + 1)) m (upd t m true)) = (andD b m && xor (b m false) (b m true))
    rw [hv false, hv true]
    cases andD b m <;> cases b m false <;> cases b m true <;> rfl

/-- block j of the input: bit j of every row. -/
def partG (K i : Nat) : Nat := md (K + 1) i

/-- the two choices for bit j of row q. -/
def bq (x0 x1 : Nat → Bool) (K q j : Nat) (v : Bool) : Bool := cond v (x1 ((K + 1) * q + j)) (x0 ((K + 1) * q + j))

theorem rowA_sel (x0 x1 : Nat → Bool) (K q : Nat) (s : Nat → Bool) :
    ∀ j, j ≤ K + 1 → rowA (sel (partG K) x0 x1 s) K q j = andP (bq x0 x1 K q) j s
  | 0, _ => rfl
  | j + 1, hj => by
    show (rowA (sel (partG K) x0 x1 s) K q j && sel (partG K) x0 x1 s ((K + 1) * q + j)) = (andP (bq x0 x1 K q) j s && bq x0 x1 K q j (s j))
    rw [rowA_sel x0 x1 K q s j (Nat.le_of_succ_le hj)]
    show (_ && cond (s (md (K + 1) ((K + 1) * q + j))) _ _) = _
    rw [md_pos K q j hj]
    rfl

/-- the GIP of the differences x0 xor x1. -/
def gipD (x0 x1 : Nat → Bool) (K : Nat) : Nat → Bool
  | 0 => false
  | r + 1 => xor (gipD x0 x1 K r) (andD (bq x0 x1 K r) (K + 1))

/-- **cube_gip**: the XOR of GIP_{K+1} over the 2^(K+1) block corners spanned by x0, x1 is the GIP of x0 xor x1. -/
theorem cube_gip (x0 x1 : Nat → Bool) (K : Nat) (t : Nat → Bool) :
    ∀ r, xs (fun s => gip (sel (partG K) x0 x1 s) K r) (K + 1) t = gipD x0 x1 K r
  | 0 => xs_false (K + 1) t
  | r + 1 => by
    rw [xs_congr (fun s => gip (sel (partG K) x0 x1 s) K (r + 1))
      (fun s => xor (gip (sel (partG K) x0 x1 s) K r) (andP (bq x0 x1 K r) (K + 1) s)) (K + 1) t (fun s _ => by
        show xor (gip (sel (partG K) x0 x1 s) K r) (rowA (sel (partG K) x0 x1 s) K r (K + 1)) = _
        rw [rowA_sel x0 x1 K r s (K + 1) (Nat.le_refl _)]),
      xs_xor, cube_gip x0 x1 K t r, cube_and]
    rfl

end LibAccGipCube

#print axioms LibAccGipCube.upd_ne
#print axioms LibAccGipCube.upd_eq
#print axioms LibAccGipCube.xs_congr
#print axioms LibAccGipCube.xs_and
#print axioms LibAccGipCube.xs_xor
#print axioms LibAccGipCube.xs_false
#print axioms LibAccGipCube.cube_and
#print axioms LibAccGipCube.rowA_sel
#print axioms LibAccGipCube.cube_gip
