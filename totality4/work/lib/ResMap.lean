/-
  lib/ResMap.lean — T46 shared library: ring homomorphisms commute with the Sylvester resultant.
  If φ : R → S preserves +, ·, −, 0, 1 then  φ(Res_n(f, g)) = Res_n(φ f, φ g)  (coefficientwise image),
  e.g. reduction of an integer resultant modulo p is the resultant of the reductions.
    cf_map, cf_zeros_map, sylv_map   entries of the Sylvester matrix
    res_map                          the theorem (lib/DetHom.det_map, lib/Det.det_ext)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SylvRes
import lib.DetHom

namespace LibResMap
open DetChain LibRing LibDet LibDetPolyList LibSylvRes

variable {R S : Type} (K : CRing R) (L : CRing S) (φ : R → S)
  (hadd : ∀ a b, φ (K.add a b) = L.add (φ a) (φ b)) (hmul : ∀ a b, φ (K.mul a b) = L.mul (φ a) (φ b))
  (hneg : ∀ a, φ (K.neg a) = L.neg (φ a)) (hzero : φ K.zero = L.zero) (hone : φ K.one = L.one)

include hzero in
theorem cf_map : ∀ (f : List R) (k : Nat), cf L (f.map φ) k = φ (cf K f k)
  | [], _ => hzero.symm
  | _ :: _, 0 => rfl
  | _ :: f, k + 1 => cf_map f k

include hzero in
theorem cf_zeros_map (f : List R) : ∀ (i k : Nat), cf L (zeros L i ++ f.map φ) k = φ (cf K (zeros K i ++ f) k)
  | 0, k => cf_map K L φ hzero f k
  | _ + 1, 0 => hzero.symm
  | i + 1, k + 1 => cf_zeros_map f i k

include hzero in
theorem sylv_map (n : Nat) (f g : List R) (i k : Nat) :
    sylv L n (f.map φ) (g.map φ) i k = φ (sylv K n f g i k) := by
  show cf L (cond (Nat.blt i n) (zeros L i ++ f.map φ) (zeros L (i - n) ++ g.map φ)) k
    = φ (cf K (cond (Nat.blt i n) (zeros K i ++ f) (zeros K (i - n) ++ g)) k)
  cases Nat.blt i n with
  | true => exact cf_zeros_map K L φ hzero f i k
  | false => exact cf_zeros_map K L φ hzero g (i - n) k

include hadd hmul hneg hzero hone in
/-- **φ(Res_n(f, g)) = Res_n(φ f, φ g).** -/
theorem res_map (n m : Nat) (f g : List R) :
    φ (det K (n + m) (sylv K n f g)) = det L (n + m) (sylv L n (f.map φ) (g.map φ)) := by
  rw [LibDetHom.det_map K L φ hadd hmul hneg hzero hone]
  exact det_ext L (n + m) _ _ (fun i j _ _ => (sylv_map K L φ hzero n f g i j).symm)

end LibResMap

#print axioms LibResMap.cf_map
#print axioms LibResMap.cf_zeros_map
#print axioms LibResMap.sylv_map
#print axioms LibResMap.res_map
