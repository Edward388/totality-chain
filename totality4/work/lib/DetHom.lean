/-
  lib/DetHom.lean — T46 shared library, cycle 735 (G631a): ring homomorphisms commute with determinant, D_k, c_k.

  If φ : R → S preserves addition, multiplication, negation, 0, 1:
    sum_map, pw_map, sg_map, castN_map
    det_map       φ (det M) = det (φ ∘ M)
    Dn_map        φ (D_k(A, B, x)) = D_k(φA, φB, φx)
    c_map         φ (c_k(M)) = c_k(φ ∘ M)
  Lean 4 core only, no axioms.
-/
import lib.TPoly

namespace LibDetHom
open DetChain LibRing LibSum LibDet

variable {R S : Type} (K : CRing R) (L : CRing S) (φ : R → S)
  (hadd : ∀ a b, φ (K.add a b) = L.add (φ a) (φ b)) (hmul : ∀ a b, φ (K.mul a b) = L.mul (φ a) (φ b))
  (hneg : ∀ a, φ (K.neg a) = L.neg (φ a)) (hzero : φ K.zero = L.zero) (hone : φ K.one = L.one)

include hadd hzero in
theorem sum_map {A : Type} (f : A → R) : ∀ l : List A, φ (sum (toSemi K) f l) = sum (toSemi L) (fun a => φ (f a)) l
  | [] => hzero
  | a :: l => by
    show φ (K.add (f a) (sum (toSemi K) f l)) = L.add (φ (f a)) _
    rw [hadd, sum_map f l]

include hmul hone in
theorem pw_map (a : R) : ∀ n, φ (pw K a n) = pw L (φ a) n
  | 0 => hone
  | n + 1 => by show φ (K.mul (pw K a n) a) = L.mul _ _; rw [hmul, pw_map a n]

include hmul hneg hone in
theorem sg_map (j : Nat) : φ (sg K j) = sg L j := by
  show φ (pw K (K.neg K.one) j) = pw L (L.neg L.one) j
  rw [pw_map K L φ hmul hone, hneg, hone]

include hadd hmul hneg hzero hone in
theorem det_map : ∀ (n : Nat) (M : Nat → Nat → R), φ (det K n M) = det L n (fun i j => φ (M i j))
  | 0, _ => hone
  | n + 1, M => by
    show φ (sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (M 0 j)) (det K n (minor M j))) (rng (n + 1)))
      = sum (toSemi L) (fun j => L.mul (L.mul (sg L j) (φ (M 0 j))) (det L n (minor (fun i j => φ (M i j)) j))) (rng (n + 1))
    rw [sum_map K L φ hadd hzero]
    apply sum_ext (toSemi L); intro j
    rw [hmul, hmul, sg_map K L φ hmul hneg hone, det_map n (minor M j)]
    rfl

include hadd hmul hneg hzero hone in
theorem Dn_map : ∀ (n k : Nat) (A B : Nat → Nat → R) (x : R),
    φ (LibDetPoly.Dn K n A B x k) = LibDetPoly.Dn L n (fun i j => φ (A i j)) (fun i j => φ (B i j)) (φ x) k
  | 0, 0, A, B, x => hone
  | 0, _ + 1, _, _, _ => hzero
  | n + 1, 0, A, B, x => by
    show φ (det K (n + 1) (LibDetPert.pl K A B x)) = det L (n + 1) (LibDetPert.pl L _ _ (φ x))
    rw [det_map K L φ hadd hmul hneg hzero hone]
    apply det_ext; intro i j _ _
    show φ (K.add (A i j) (K.mul x (B i j))) = L.add (φ (A i j)) (L.mul (φ x) (φ (B i j)))
    rw [hadd, hmul]
  | n + 1, k + 1, A, B, x => by
    show φ (sum (toSemi K) (fun j => K.mul (sg K j) (K.add (K.mul (B 0 j) (LibDetPoly.Dn K n (minor A j) (minor B j) x k))
        (K.mul (A 0 j) (LibDetPoly.Dn K n (minor A j) (minor B j) x (k + 1))))) (rng (n + 1))) = _
    rw [sum_map K L φ hadd hzero]
    apply sum_ext (toSemi L); intro j
    rw [hmul, hadd, hmul, hmul, sg_map K L φ hmul hneg hone, Dn_map n k (minor A j) (minor B j) x, Dn_map n (k + 1) (minor A j) (minor B j) x]
    rfl

include hadd hmul hneg hzero hone in
theorem idM_map (i j : Nat) : φ (idM K i j) = idM L i j := by
  show φ (LibLegSum.indK (toSemi K) (decide (i = j))) = LibLegSum.indK (toSemi L) (decide (i = j))
  cases decide (i = j) with
  | true => exact hone
  | false => exact hzero

include hadd hmul hneg hzero hone in
/-- **φ (c_k(M)) = c_k(φ ∘ M).** -/
theorem c_map (k n : Nat) (M : Nat → Nat → R) : φ (LibCharPolyC.c K k n M) = LibCharPolyC.c L k n (fun i j => φ (M i j)) := by
  show φ (K.mul (sg K k) (LibDetPoly.Dn K n (idM K) (LibCharCoef.neg K M) K.zero k))
    = L.mul (sg L k) (LibDetPoly.Dn L n (idM L) (LibCharCoef.neg L (fun i j => φ (M i j))) L.zero k)
  rw [hmul, sg_map K L φ hmul hneg hone, Dn_map K L φ hadd hmul hneg hzero hone, hzero]
  congr 1
  exact LibCharCoef.D_ext L n k _ _ _ _ L.zero (fun i j _ _ => idM_map K L φ hadd hmul hneg hzero hone i j)
    (fun i j _ _ => hneg _)

end LibDetHom

#print axioms LibDetHom.det_map
#print axioms LibDetHom.c_map

#print axioms LibDetHom.sum_map
#print axioms LibDetHom.pw_map
#print axioms LibDetHom.sg_map
#print axioms LibDetHom.Dn_map
#print axioms LibDetHom.idM_map
