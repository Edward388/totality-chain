/-
  lang/DetBlock — T52 (tool for T21), cycle 802: **block-triangular determinants, every size**.
  Columns A (k of them) followed by columns B (m of them) that vanish in the first k rows:
      det (m + k) (A ++ B) = det k A · det m (B with its first k rows dropped).
    lapS_mul     a Laplace walk whose minors factor as D(zs ++ B) = D'(zs) · X factors as (walk of D') · X
    ZR k B       every column of B vanishes in rows 0 … k − 1;   shN k B   B with rows 0 … k − 1 dropped
    det_block    the block formula (induction on k; DetNChain.lapS_split, DetTri.lapS_z0)
  This is the inductive step behind Koszul/Bianchi determinants of general size (T21).
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.DetTri
import lib.RingTac

namespace DetBlock

open DetChain DetN DetTri

variable {R : Type} (K : CRing R)

def ZR : Nat → List (Nat → R) → Prop
  | 0, _ => True
  | k + 1, B => Z0 K B ∧ ZR k (B.map shc)

def shN : Nat → List (Nat → R) → List (Nat → R)
  | 0, B => B
  | k + 1, B => shN k (B.map shc)

theorem sgn_fac (j : Nat) (a d X : R) : sgn K j (K.mul a (K.mul d X)) = K.mul (sgn K j (K.mul a d)) X := by
  have e : K.mul a (K.mul d X) = K.mul X (K.mul a d) := by lib_ring
  rw [e, sgn_mul]
  lib_ring

theorem lapS_mul (D D' : List (Nat → R) → R) (X : R) (B : List (Nat → R)) (k : Nat)
    (H : ∀ zs : List (Nat → R), zs.length = k → D ((zs ++ B).map shc) = K.mul (D' (zs.map shc)) X) :
    ∀ (xs pre : List (Nat → R)), (pre ++ xs).length = k + 1 → lapS K D pre xs B = K.mul (lapS K D' pre xs []) X
  | [], _, _ => by
    show K.zero = K.mul K.zero X
    rw [zero_mul' K]
  | x :: xs, pre, hl => by
    have h2 : (pre ++ x :: xs).length = pre.length + (xs.length + 1) := len_app' pre (x :: xs)
    have h3 : (pre ++ xs).length + 1 = k + 1 := by
      rw [len_app']
      exact h2.symm.trans hl
    have hk : (pre ++ xs).length = k := Nat.succ.inj h3
    have hl' : ((pre ++ [x]) ++ xs).length = k + 1 := by
      rw [app_assoc' pre [x] xs]
      exact hl
    show K.add (sgn K pre.length (K.mul (x 0) (D ((pre ++ (xs ++ B)).map shc)))) (lapS K D (pre ++ [x]) xs B)
      = K.mul (K.add (sgn K pre.length (K.mul (x 0) (D' ((pre ++ (xs ++ [])).map shc)))) (lapS K D' (pre ++ [x]) xs [])) X
    rw [← app_assoc' pre xs B, H (pre ++ xs) hk, lapS_mul D D' X B k H xs (pre ++ [x]) hl', app_nil', sgn_fac]
    lib_ring

/-- **Block-triangular determinant.** -/
theorem det_block (m : Nat) : ∀ (k : Nat) (A B : List (Nat → R)), A.length = k → B.length = m → ZR K k B →
    det K (m + k) (A ++ B) = K.mul (det K k A) (det K m (shN k B))
  | 0, [], B, _, _, _ => (K.one_mul _).symm
  | 0, _ :: _, _, hA, _, _ => Nat.noConfusion hA
  | k + 1, A, B, hA, hB, ⟨h0, hz⟩ => by
    have H : ∀ zs : List (Nat → R), zs.length = k →
        det K (m + k) ((zs ++ B).map shc) = K.mul (det K k (zs.map shc)) (det K m (shN k (B.map shc))) := fun zs hz' => by
      rw [map_app']
      exact det_block m k (zs.map shc) (B.map shc) ((len_map' shc zs).trans hz') ((len_map' shc B).trans hB) hz
    show lapS K (det K (m + k)) [] (A ++ B) [] = K.mul (lapS K (det K k) [] A []) (det K m (shN k (B.map shc)))
    rw [lapS_split K (det K (m + k)) [] A B [], app_nil', lapS_z0 K (det K (m + k)) B ([] ++ A) [] h0, add_zero' K]
    exact lapS_mul K (det K (m + k)) (det K k) _ B k H A [] hA

end DetBlock

#print axioms DetBlock.sgn_fac
#print axioms DetBlock.lapS_mul
#print axioms DetBlock.det_block
