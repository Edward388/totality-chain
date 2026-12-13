/-
  ns/FlatV.lean — T37 goal NS-CN1c-8 (a) (coordinates of a Galerkin field): a field u : K3 → V on a list of modes
  ks is flattened to 6·|ks| rational coordinates (re and im of the x, y, z components of each mode, mode after
  mode). The coordinate dot product is the mode sum of the real dot products, so the lattice argument
  (ns/GridStepA, sums Σ_{i<m}) reads the Galerkin quantities (Σ_k Re⟨u_k, w_k⟩, Σ_k |u_k|²).
    flat          the coordinates (match on the index, six arms and a shift by 6)
    vdot          real dot product of two vectors of V
    sum_shift6    Σ_{i<m+6} f i = Σ_{i<6} f i + Σ_{i<m} f (i + 6)
    lsumK         right fold of a mode function over the list
    flat_dot      Σ_{i<6|ks|} flat u i · flat w i = Σ_{k∈ks} vdot (u k) (w k)
    flat_norm     the same with w = u and vnorm2
    qsum_cons, qsum_lsum   the chain's left fold qsum agrees with lsumK
  Lean 4 core plus ns/GalerkinQ, ns/AcuteSum. Proofs by hand.
-/
import ns.GalerkinQ
import ns.AcuteSum

namespace FlatV
open LibRat LibRing AcuteSum GalerkinQ

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- The coordinates of u on the modes ks. -/
def flat : List K3 → (K3 → V) → Nat → Q
  | [], _, _ => ratR.zero
  | k :: _, u, 0 => (u k).x.re
  | k :: _, u, 1 => (u k).x.im
  | k :: _, u, 2 => (u k).y.re
  | k :: _, u, 3 => (u k).y.im
  | k :: _, u, 4 => (u k).z.re
  | k :: _, u, 5 => (u k).z.im
  | _ :: ks, u, i + 6 => flat ks u i

/-- Real dot product on V. -/
def vdot (a b : V) : Q :=
  A (A (A (A (A (M a.x.re b.x.re) (M a.x.im b.x.im)) (M a.y.re b.y.re)) (M a.y.im b.y.im))
    (M a.z.re b.z.re)) (M a.z.im b.z.im)

/-- Right fold of a mode function. -/
def lsumK (f : K3 → Q) : List K3 → Q
  | [] => ratR.zero
  | k :: ks => A (f k) (lsumK f ks)

theorem sum_shift6 (f : Nat → Q) : ∀ m, sumQ f (m + 6) = A (sumQ f 6) (sumQ (fun i => f (i + 6)) m)
  | 0 => by
    show sumQ f 6 = A (sumQ f 6) ratR.zero
    lib_ring
  | m + 1 => by
    show A (sumQ f (m + 6)) (f (m + 6)) = A (sumQ f 6) (A (sumQ (fun i => f (i + 6)) m) (f (m + 6)))
    rw [sum_shift6 f m]
    lib_ring

/-- **Coordinates turn the coordinate dot product into the mode sum.** -/
theorem flat_dot (u w : K3 → V) : ∀ ks : List K3,
    sumQ (fun i => M (flat ks u i) (flat ks w i)) (6 * ks.length) = lsumK (fun k => vdot (u k) (w k)) ks
  | [] => rfl
  | k :: ks => by
    have e := sum_shift6 (fun i => M (flat (k :: ks) u i) (flat (k :: ks) w i)) (6 * ks.length)
    have e6 : sumQ (fun i => M (flat (k :: ks) u i) (flat (k :: ks) w i)) 6 = vdot (u k) (w k) := by
      show A (A (A (A (A (A ratR.zero (M (u k).x.re (w k).x.re)) (M (u k).x.im (w k).x.im))
        (M (u k).y.re (w k).y.re)) (M (u k).y.im (w k).y.im)) (M (u k).z.re (w k).z.re))
        (M (u k).z.im (w k).z.im) = vdot (u k) (w k)
      unfold vdot
      lib_ring
    have es : sumQ (fun i => M (flat (k :: ks) u (i + 6)) (flat (k :: ks) w (i + 6))) (6 * ks.length)
        = lsumK (fun k => vdot (u k) (w k)) ks := flat_dot u w ks
    show sumQ (fun i => M (flat (k :: ks) u i) (flat (k :: ks) w i)) (6 * ks.length + 6)
      = A (vdot (u k) (w k)) (lsumK (fun k => vdot (u k) (w k)) ks)
    rw [e, e6, es]

theorem vdot_self (a : V) : vdot a a = vnorm2 a := by
  show _ = addQ (addQ (cnorm2 a.x) (cnorm2 a.y)) (cnorm2 a.z)
  unfold vdot cnorm2
  show _ = A (A (A (M a.x.re a.x.re) (M a.x.im a.x.im)) (A (M a.y.re a.y.re) (M a.y.im a.y.im)))
    (A (M a.z.re a.z.re) (M a.z.im a.z.im))
  lib_ring

theorem lsum_congr (f g : K3 → Q) (h : ∀ k, f k = g k) : ∀ ks : List K3, lsumK f ks = lsumK g ks
  | [] => rfl
  | k :: ks => by
    show A (f k) (lsumK f ks) = A (g k) (lsumK g ks)
    rw [h k, lsum_congr f g h ks]

/-- **The coordinate norm is the mode sum of |u_k|².** -/
theorem flat_norm (u : K3 → V) (ks : List K3) :
    sumQ (fun i => M (flat ks u i) (flat ks u i)) (6 * ks.length) = lsumK (fun k => vnorm2 (u k)) ks :=
  (flat_dot u u ks).trans (lsum_congr _ _ (fun k => vdot_self (u k)) ks)

theorem foldl_shift (f : K3 → Q) : ∀ (ks : List K3) (a : Q),
    ks.foldl (fun s p => addQ s (f p)) a = A a (ks.foldl (fun s p => addQ s (f p)) zeroQ)
  | [], a => by
    show a = A a ratR.zero
    lib_ring
  | k :: ks, a => by
    show ks.foldl (fun s p => addQ s (f p)) (addQ a (f k))
      = A a (ks.foldl (fun s p => addQ s (f p)) (addQ zeroQ (f k)))
    rw [foldl_shift f ks (addQ a (f k)), foldl_shift f ks (addQ zeroQ (f k))]
    show A (A a (f k)) _ = A a (A (A ratR.zero (f k)) _)
    lib_ring

/-- **The chain's left fold qsum is the right fold lsumK.** -/
theorem qsum_lsum (f : K3 → Q) : ∀ ks : List K3, qsum ks f = lsumK f ks
  | [] => rfl
  | k :: ks => by
    show ks.foldl (fun s p => addQ s (f p)) (addQ zeroQ (f k)) = A (f k) (lsumK f ks)
    rw [foldl_shift f ks (addQ zeroQ (f k))]
    have e : ks.foldl (fun s p => addQ s (f p)) zeroQ = lsumK f ks := qsum_lsum f ks
    rw [e]
    show A (A ratR.zero (f k)) (lsumK f ks) = A (f k) (lsumK f ks)
    lib_ring

end FlatV

#print axioms FlatV.flat
#print axioms FlatV.sum_shift6
#print axioms FlatV.flat_dot
#print axioms FlatV.vdot_self
#print axioms FlatV.lsum_congr
#print axioms FlatV.flat_norm
#print axioms FlatV.foldl_shift
#print axioms FlatV.qsum_lsum
