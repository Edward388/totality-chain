/-
  ym/PairCells — T45, G78m 6f-A′-1d (middle range): the n = 0 pair sum on x ∈ [0.7936, 0.9502].
    cellOK Q J p p′   Nat check of one cell [p/Q, p′/Q] (PairCert.chk with M ≤ P, and the tail test of PairCover.cell_all)
    chainOK Q J p ps  every consecutive cell of the chain p, ps is cellOK
    chain_cover       chainOK ⇒ ∀ x with p ≤ Qx ≤ last, ∀ d, 0 ≤ sumT x (J + d)
    mid_cover         51 cells, Q = 10000, J = 11:  7936 ≤ 10000·x ≤ 9502, x ≤ 1  ⇒  ∀ d, 0 ≤ sumT x (11 + d)
  Lean 4 core only, no axioms.
-/
import ym.PairCover

namespace PairCells

open YMChain LinkIntegral SU2Char N0Small

/-- one cell [p/Q, p′/Q] with Q = q + 1 and J pairs -/
def cellOK (q J p p' : Nat) : Bool :=
  Nat.ble (PairCert.chk p p' (q + 1) 0 J).2.1 (PairCert.chk p p' (q + 1) 0 J).1 &&
    Nat.ble ((J + 2) * p' ^ (4 * J + 3)) ((J + 1) * (q + 1) ^ (4 * J + 3))

/-- all consecutive cells of the chain p :: ps -/
def chainOK (q J : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | p, p' :: ps => cellOK q J p p' && chainOK q J p' ps

/-- last point of the chain -/
def lastP : Nat → List Nat → Nat
  | p, [] => p
  | _, p' :: ps => lastP p' ps

theorem band_l (a b : Bool) (h : (a && b) = true) : a = true := by
  cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h

theorem band_r (a b : Bool) (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem cell_of (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (q J p p' : Nat) (hx0 : O.le K.zero x)
    (hx1 : O.le x K.one) (hc : cellOK q J p p' = true)
    (hl : O.le (cN K p) (K.mul (cN K (q + 1)) x)) (hu : O.le (K.mul (cN K (q + 1)) x) (cN K p')) :
    ∀ d, O.le K.zero (N0Split.sumT K x (J + d)) :=
  PairCover.cell_all K O h1 h10 x p p' q J hx0 hx1 hl hu (band_l _ _ hc) (band_r _ _ hc)

/-- **chain cover**: a certified chain of cells covers [p/Q, last/Q] -/
theorem chain_cover (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (q J : Nat) (hx0 : O.le K.zero x)
    (hx1 : O.le x K.one) : ∀ (ps : List Nat) (p p' : Nat), chainOK q J p (p' :: ps) = true →
    O.le (cN K p) (K.mul (cN K (q + 1)) x) → O.le (K.mul (cN K (q + 1)) x) (cN K (lastP p' ps)) →
    ∀ d, O.le K.zero (N0Split.sumT K x (J + d))
  | [], p, p', hc, hl, hu => cell_of K O h1 h10 x q J p p' hx0 hx1 (band_l _ _ hc) hl hu
  | p'' :: ps, p, p', hc, hl, hu => by
    cases O.le_total (K.mul (cN K (q + 1)) x) (cN K p') with
    | inl h => exact cell_of K O h1 h10 x q J p p' hx0 hx1 (band_l _ _ hc) hl h
    | inr h => exact chain_cover h1 h10 x q J hx0 hx1 ps p' p'' (band_r _ _ hc) h hu

/-- the 51-cell chain on [0.7936, 0.9502] (generator work/cert/A/n0/paircells.py, Q = 10000) -/
def midPts : List Nat :=
  [8136, 8336, 8536, 8636, 8736, 8786, 8836, 8886, 8936, 8986, 9036, 9061, 9086, 9111, 9136, 9161, 9186, 9211,
   9223, 9235, 9247, 9259, 9271, 9283, 9295, 9307, 9319, 9331, 9343, 9355, 9367, 9379, 9391, 9403, 9409, 9415,
   9421, 9427, 9433, 9439, 9445, 9451, 9457, 9463, 9469, 9475, 9481, 9487, 9493, 9499, 9502]

set_option maxHeartbeats 0 in
theorem mid_ok : chainOK 9999 11 7936 midPts = true := by decide +kernel

theorem mid_last : lastP 7936 midPts = 9502 := rfl

/-- **middle range**: 0.7936 ≤ x ≤ 0.9502 ⇒ every truncation from 11 pairs on is ≥ 0 -/
theorem mid_cover (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x)
    (hx1 : O.le x K.one) (hl : O.le (cN K 7936) (K.mul (cN K 10000) x))
    (hu : O.le (K.mul (cN K 10000) x) (cN K 9502)) : ∀ d, O.le K.zero (N0Split.sumT K x (11 + d)) := by
  have e : midPts = 8136 :: (midPts.drop 1) := rfl
  have hc := mid_ok
  rw [e] at hc
  exact chain_cover K O h1 h10 x 9999 11 hx0 hx1 (midPts.drop 1) 7936 8136 hc hl hu

end PairCells

#print axioms PairCells.band_l
#print axioms PairCells.band_r
#print axioms PairCells.cell_of
#print axioms PairCells.chain_cover
#print axioms PairCells.mid_ok
#print axioms PairCells.mid_cover
