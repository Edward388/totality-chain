/-
  ns/ProjBd.lean — T37 goal G795cnB-S2b (the Leray projection and componentwise bounds): for k with |k|^2 /= 0 and
  VBd w L, the projection P_k w = w - k (k . w) / |k|^2 satisfies VBd (P_k w) (4 L). The scalar part is bounded by
  |k_i| (sum_j |k_j|) / |k|^2 <= 3, from |a| |b| <= a^2 + b^2 for integers.
    qabs_sq       |a|^2 = a^2
    prod_le       |a| |b| <= a^2 + b^2
    k2_eq         |k|^2 = k1^2 + k2^2 + k3^2 in Q
    row_le        |a| (|a| + |b| + |c|) <= 3 (a^2 + b^2 + c^2)
    bd_self       s >= 0 bounds itself
    three_id      3 L - L s P = L s (3 K - P) when s K = 1
    vbd_kpart     the scalar part is bounded by 3 L
    vbd_proj      the statement
  Lean 4 core plus ns/VsumBd, ns/ScaleBack, ns/GridCoer. Proofs by hand.
-/
import ns.VsumBd
import ns.ScaleBack
import ns.GridCoer

namespace ProjBd
open LibRat LibRing GalerkinQ BdLip CxBd VsumBd

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **|a|^2 = a^2.** -/
theorem qabs_sq (a : Int) : M (qAbs a) (qAbs a) = M (qI a) (qI a) := by
  cases a with
  | ofNat m => rfl
  | negSucc m =>
    have hn : qI (Int.negSucc m) = N (qI (Int.ofNat (m + 1))) := (CrossBasis.qI_neg (Int.ofNat (m + 1))).symm
    show M (qI (Int.ofNat (m + 1))) (qI (Int.ofNat (m + 1))) = M (qI (Int.negSucc m)) (qI (Int.negSucc m))
    rw [hn]
    lib_ring

/-- **|a| |b| <= a^2 + b^2.** -/
theorem prod_le (a b : Int) : ratPos.nn (A (A (M (qI a) (qI a)) (M (qI b) (qI b))) (N (M (qAbs a) (qAbs b)))) := by
  rw [← qabs_sq a, ← qabs_sq b]
  generalize qAbs a = X
  generalize qAbs b = Y
  have e := half_two (A (A (M X X) (M Y Y)) (N (M X Y)))
  have f : M (A ratR.one ratR.one) (A (A (M X X) (M Y Y)) (N (M X Y)))
      = A (A (M (A X (N Y)) (A X (N Y))) (M X X)) (M Y Y) := by lib_ring
  rw [f] at e
  rw [← e]
  exact ratPos.nn_mul _ _ half_nn
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)) (ratPos.nn_sq _))

/-- **|k|^2 as a sum of three rational squares.** -/
theorem k2_eq (k : K3) : k2 k = A (A (M (qI k.1) (qI k.1)) (M (qI k.2.1) (qI k.2.1))) (M (qI k.2.2) (qI k.2.2)) := by
  show qI (k.1 * k.1 + k.2.1 * k.2.1 + k.2.2 * k.2.2) = _
  rw [← CrossBasis.qI_add, ← CrossBasis.qI_add, ← CrossBasis.qI_mul, ← CrossBasis.qI_mul, ← CrossBasis.qI_mul]
  rfl

/-- **|a| (|a| + |b| + |c|) <= 3 (a^2 + b^2 + c^2).** -/
theorem row_le (a b c : Int) :
    ratPos.nn (A (A (A (A (M (qI a) (qI a)) (M (qI b) (qI b))) (M (qI c) (qI c)))
        (A (A (A (M (qI a) (qI a)) (M (qI b) (qI b))) (M (qI c) (qI c)))
          (A (A (M (qI a) (qI a)) (M (qI b) (qI b))) (M (qI c) (qI c)))))
      (N (A (A (M (qAbs a) (qAbs a)) (M (qAbs a) (qAbs b))) (M (qAbs a) (qAbs c))))) := by
  have pb := prod_le a b
  have pc := prod_le a c
  rw [qabs_sq a]
  exact nn_eq _ _ (by lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ pb pc)
      (ratPos.nn_add _ _ (ratPos.nn_sq (qI b)) (ratPos.nn_sq (qI c))))
      (ratPos.nn_add _ _ (ratPos.nn_sq (qI b)) (ratPos.nn_sq (qI c))))

/-- **3 L - L s P = L s (3 K - P) when K s = 1.** -/
theorem three_id (L s K P : Q) (e : M K s = ratR.one) :
    A (A (A L L) L) (N (M L (M s P))) = M L (M s (A (A (A K K) K) (N P))) := by
  calc A (A (A L L) L) (N (M L (M s P)))
      = A (A (A (M L (M K s)) (M L (M K s))) (M L (M K s))) (N (M L (M s P))) := by rw [e]; lib_ring
    _ = M L (M s (A (A (A K K) K) (N P))) := by lib_ring

theorem bd_self (s : Q) (hs : ratPos.nn s) : Bd s s :=
  ⟨nn_eq _ ratR.zero (by lib_ring) ratPos.nn_zero, ratPos.nn_add _ _ hs hs⟩

/-- **The scalar part k (k . w) / |k|^2 is bounded by 3 L.** -/
theorem vbd_kpart (k : K3) (hk : k2 k ≠ zeroQ) (w : V) (L : Q) (hw : VBd w L) :
    VBd (kvec k (csc (invQ (k2 k)) (kdot k w))) (A (A L L) L) := by
  have hL : ratPos.nn L := bd_nn _ _ hw.1.1
  have hs : ratPos.nn (invQ (k2 k)) := ScaleBack.nn_inv' _ (GridCoer.k2_nn k)
  have hsk : M (k2 k) (invQ (k2 k)) = ratR.one := mul_invQ (k2 k) hk
  have hsD := cbd_sc _ _ _ _ (bd_self _ hs) (cbd_kdot k w L hw)
  have r1 : ratPos.nn (A (A (A (k2 k) (k2 k)) (k2 k))
      (N (A (A (M (qAbs k.1) (qAbs k.1)) (M (qAbs k.1) (qAbs k.2.1))) (M (qAbs k.1) (qAbs k.2.2))))) := by
    rw [k2_eq]
    exact nn_eq _ _ (by lib_ring) (row_le k.1 k.2.1 k.2.2)
  have r2 : ratPos.nn (A (A (A (k2 k) (k2 k)) (k2 k))
      (N (A (A (M (qAbs k.2.1) (qAbs k.1)) (M (qAbs k.2.1) (qAbs k.2.1))) (M (qAbs k.2.1) (qAbs k.2.2))))) := by
    rw [k2_eq]
    exact nn_eq _ _ (by lib_ring) (row_le k.2.1 k.1 k.2.2)
  have r3 : ratPos.nn (A (A (A (k2 k) (k2 k)) (k2 k))
      (N (A (A (M (qAbs k.2.2) (qAbs k.1)) (M (qAbs k.2.2) (qAbs k.2.1))) (M (qAbs k.2.2) (qAbs k.2.2))))) := by
    rw [k2_eq]
    exact nn_eq _ _ (by lib_ring) (row_le k.2.2 k.1 k.2.1)
  have comp : ∀ (z : Int) (P : Q), ratPos.nn (A (A (A (k2 k) (k2 k)) (k2 k)) (N P)) →
      M (qAbs z) (M (invQ (k2 k)) (A (A (M (qAbs k.1) L) (M (qAbs k.2.1) L)) (M (qAbs k.2.2) L)))
        = M L (M (invQ (k2 k)) P) →
      CBd (csc (qI z) (csc (invQ (k2 k)) (kdot k w))) (A (A L L) L) := by
    intro z P hP eP
    refine cbd_mono _ _ _ (cbd_sc _ _ _ _ (bd_qI z) hsD) ?_
    rw [eP, three_id L (invQ (k2 k)) (k2 k) P hsk]
    exact ratPos.nn_mul _ _ hL (ratPos.nn_mul _ _ hs hP)
  exact ⟨comp k.1 _ r1 (by lib_ring), comp k.2.1 _ r2 (by lib_ring), comp k.2.2 _ r3 (by lib_ring)⟩

/-- **The Leray projection at a nonzero mode at most quadruples a componentwise bound.** -/
theorem vbd_proj (k : K3) (hk : k2 k ≠ zeroQ) (w : V) (L : Q) (hw : VBd w L) :
    VBd (proj k w) (A L (A (A L L) L)) := by
  have hn' : Bd (N ratR.one) ratR.one :=
    ⟨nn_eq (A ratR.one (N (N ratR.one))) (A ratR.one ratR.one) (by lib_ring) (ratPos.nn_add _ _ ex_one_nn ex_one_nn),
     nn_eq (A ratR.one (N ratR.one)) ratR.zero (by lib_ring) ratPos.nn_zero⟩
  have hn : Bd (negQ oneQ) ratR.one := hn'
  have h3 := vbd_sc _ _ _ _ hn (vbd_kpart k hk w L hw)
  refine vbd_mono _ _ _ (vbd_add _ _ _ _ hw h3) ?_
  exact nn_eq _ ratR.zero (by lib_ring) ratPos.nn_zero

end ProjBd

#print axioms ProjBd.qabs_sq
#print axioms ProjBd.prod_le
#print axioms ProjBd.k2_eq
#print axioms ProjBd.row_le
#print axioms ProjBd.three_id
#print axioms ProjBd.bd_self
#print axioms ProjBd.vbd_kpart
#print axioms ProjBd.vbd_proj
