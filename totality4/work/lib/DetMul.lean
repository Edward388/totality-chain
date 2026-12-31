/-
  lib/DetMul.lean — T46 shared library, cycle 310 (G2c): multiplicativity of the determinant (general n).

    vals_choices   l ∈ choices n r ⇒ values < n
    det_mul        det n (AB) = det n A · det n B
  (DetExpand.det_mul_expand: det(AB) = Σ_l Π A_{i,l_i} det(B_l), DetSel.det_sel: det(B_l) = det(I_l) det B,
   applying the same expansion to B = I gives Σ_l Π A_{i,l_i} det(I_l) = det(AI) = det A.)
  Lean 4 core only, no axioms.
-/
import lib.DetSel

namespace LibDetMul
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetExpand LibDetSel LibDetAlt

theorem vals_choices (n : Nat) : ∀ (r : Nat) (l : List Nat), l ∈ choices n r → ∀ x, x ∈ l → x < n
  | 0, l, h, x, hx => by
    cases h with
    | head => exact nomatch hx
    | tail _ h' => exact nomatch h'
  | r + 1, l, h, x, hx => by
    obtain ⟨l0, hl0, hl⟩ := mem_bindL h
    obtain ⟨k, hk, e⟩ := LibEulerFF.mem_map_inv (fun k => l0 ++ [k]) hl
    rw [← e] at hx
    cases LibBinom.mem_app_single hx with
    | inl h1 => exact vals_choices n r l0 hl0 x h1
    | inr h2 => rw [h2]; exact LibBinom.mem_rng hk

variable {R : Type} (K : CRing R)

theorem rowsC_sel (n : Nat) (B : Nat → Nat → R) (l : List Nat) (hl : l.length = n) :
    det K n (rowsC B l B) = det K n (selR B l) :=
  det_ext K n _ _ (fun i j hi _ => by
    show cond (Nat.blt i l.length) _ _ = _
    rw [hl, blt_true hi]; rfl)

/-- **det(AB) = det A · det B.** -/
theorem det_mul (n : Nat) (A B : Nat → Nat → R) :
    det K n (mmul (toSemi K) n A B) = K.mul (det K n A) (det K n B) := by
  have key : ∀ C : Nat → Nat → R, sum (toSemi K) (fun l => K.mul (prodA K A l) (det K n (rowsC C l C))) (choices n n)
      = K.mul (sum (toSemi K) (fun l => K.mul (prodA K A l) (det K n (rowsC (idM K) l (idM K)))) (choices n n)) (det K n C) := by
    intro C
    rw [show K.mul (sum (toSemi K) (fun l => K.mul (prodA K A l) (det K n (rowsC (idM K) l (idM K)))) (choices n n)) (det K n C)
      = sum (toSemi K) (fun l => K.mul (K.mul (prodA K A l) (det K n (rowsC (idM K) l (idM K)))) (det K n C)) (choices n n)
      from sum_mul (toSemi K) _ _ _]
    apply sum_ext_mem (toSemi K); intro l hl
    have hlen := len_choices n n l hl
    rw [rowsC_sel K n C l hlen, rowsC_sel K n (idM K) l hlen,
      det_sel K n C (n * n * n + 1) l hlen (vals_choices n n l hl) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_left _ _))]
    lib_ring
  rw [det_mul_expand, key B, ← det_mul_expand]
  rw [det_ext K n (mmul (toSemi K) n A (idM K)) A (fun i j _ hj => mmul_ident_r (toSemi K) n A i hj)]

end LibDetMul

#print axioms LibDetMul.vals_choices
#print axioms LibDetMul.det_mul

#print axioms LibDetMul.rowsC_sel
