/-
  lang/DetRel — a column relation with leading coefficient 1 kills the determinant (LGL P2d-0, K7c, MG9d-3c-3h:
  the step of Cayley–Hamilton for the multiplication matrices of a layer). Over any commutative ring, if the
  columns c_0, c_1, …, c_t satisfy
      c_0 (r) + Σ_(k ≥ 1) x_k c_k (r) = 0   for every row r < t + 1,
  then det (c_0, …, c_t) = 0 (det_rel): replacing c_0 by the combination (DetN.det_comb) gives a zero column, and
  every term other than x_0 = 1 repeats a column (DetN.sum_in_Q), as in DetN.kernel_trivial but with leading
  coefficient 1 and no hypothesis on zero divisors. For columns and weights given as functions (lang/DetPBridge.lstC,
  lstR) the combination is the plain weighted sum sumW (comb_lst), so the relation reads
      g 0 r + Σ_(k<t) w_(k+1) g_(k+1) (r) = 0   ⇒   det (t+1) (lstC g (t+1)) = 0                      (det_rel_lst)
    det_rel, lstR, sumW, comb_lst, det_rel_lst
  Lean 4 core plus lang/DetPBridge (DetNChain); proofs by hand, no axioms.
-/
import lang.DetPBridge

namespace DetRel

open DetChain DetN
open DetPBridge (lstC len_lstC)

section
variable {R : Type} (K : CRing R)

/-- **a column relation with leading coefficient 1 kills the determinant.** -/
theorem det_rel (n : Nat) (c : Nat → R) (Q : List (Nat → R)) (xQ : List R) (hl : (c :: Q).length = n)
    (hAx : ∀ r, r < n → comb K ((K.one, c) :: zipL xQ Q) r = K.zero) : det K n (c :: Q) = K.zero := by
  have h0 := det_zero_col K n [] Q _ ((len_col [] Q _ c).trans hl) hAx
  rw [det_comb K n [] Q c hl] at h0
  have hQ : sumC K n [] Q (zipL xQ Q) = K.zero := sum_in_Q K n [] c Q [] xQ hl
  have h1 : K.add (K.mul K.one (det K n ([] ++ c :: Q))) (sumC K n [] Q (zipL xQ Q)) = K.zero := h0
  rw [hQ, add_zero', K.one_mul] at h1
  exact h1

/-- the list w 0, …, w (t − 1). -/
def lstR (w : Nat → R) : Nat → List R
  | 0 => []
  | t + 1 => w 0 :: lstR (fun k => w (k + 1)) t

/-- Σ_(k<t) w_k g_k (r). -/
def sumW (w : Nat → R) (g : Nat → Nat → R) : Nat → Nat → R
  | 0 => fun _ => K.zero
  | t + 1 => fun r => K.add (K.mul (w 0) (g 0 r)) (sumW (fun k => w (k + 1)) (fun k => g (k + 1)) t r)

theorem comb_lst : ∀ (t : Nat) (w : Nat → R) (g : Nat → Nat → R) (r : Nat),
    comb K (zipL (lstR w t) (lstC g t)) r = sumW K w g t r
  | 0, _, _, _ => rfl
  | t + 1, w, g, r => by
    show K.add (K.mul (w 0) (g 0 r)) (K.mul K.one (comb K (zipL (lstR (fun k => w (k + 1)) t)
        (lstC (fun c => g (c + 1)) t)) r))
      = K.add (K.mul (w 0) (g 0 r)) (sumW K (fun k => w (k + 1)) (fun k => g (k + 1)) t r)
    rw [K.one_mul, comb_lst t (fun k => w (k + 1)) (fun k => g (k + 1)) r]

/-- **the relation g_0 + Σ w_(k+1) g_(k+1) = 0 on all rows kills det (g_0, …, g_t).** -/
theorem det_rel_lst (t : Nat) (w : Nat → R) (g : Nat → Nat → R)
    (hrel : ∀ r, r < t + 1 → K.add (g 0 r) (sumW K (fun k => w (k + 1)) (fun k => g (k + 1)) t r) = K.zero) :
    det K (t + 1) (lstC g (t + 1)) = K.zero :=
  det_rel K (t + 1) (g 0) (lstC (fun c => g (c + 1)) t) (lstR (fun k => w (k + 1)) t)
    (congrArg (· + 1) (len_lstC t (fun c => g (c + 1)))) (fun r hr => by
      show K.add (K.mul K.one (g 0 r))
          (K.mul K.one (comb K (zipL (lstR (fun k => w (k + 1)) t) (lstC (fun c => g (c + 1)) t)) r)) = K.zero
      rw [K.one_mul, K.one_mul, comb_lst K t (fun k => w (k + 1)) (fun k => g (k + 1)) r]
      exact hrel r hr)

end

end DetRel

#print axioms DetRel.det_rel
#print axioms DetRel.lstR
#print axioms DetRel.sumW
#print axioms DetRel.comb_lst
#print axioms DetRel.det_rel_lst
