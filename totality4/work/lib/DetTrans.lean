/-
  lib/DetTrans.lean — T46 shared library, cycle 332 (G10-5b): det Aᵀ = det A (general n).

    distB, distB_sound, distB_rep    distinctness test; otherwise two coinciding positions
    sel_zero         a non-distinct choice ⇒ det(I_l) = 0
    sig l            l⁻¹ if a permutation, else l  (an involution on choices)
    det_trans        det n Aᵀ = det n A
  (DetExpand: det A = Σ_l Π A_{i,l_i} det(I_l), det Aᵀ = Σ_l Π A_{l_i,i} det(I_l); l ↦ l⁻¹ on each permutation (PermProd, PermSign), the remaining terms are 0.)
  Lean 4 core only, no axioms.
-/
import lib.ChoicesList

namespace LibDetTrans
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetExpand LibDetSel LibPermInv LibPermSign LibPermProd LibChoices LibPoly LibEulerFF

def distB : List Nat → Bool
  | [] => true
  | a :: l => !memB a l && distB l

theorem distB_sound : ∀ (l : List Nat), distB l = true → Dist l
  | [], _ => trivial
  | a :: l, h => by
    have h' : (!memB a l && distB l) = true := h
    cases hm : memB a l with
    | true => rw [hm] at h'; exact Bool.noConfusion h'
    | false =>
      rw [hm] at h'
      exact ⟨fun b hb e => not_mem_of_memB hm (e ▸ hb), distB_sound l h'⟩

theorem distB_rep : ∀ (l : List Nat), distB l = false → ∃ i j, i < j ∧ j < l.length ∧ nth l i = nth l j
  | [], h => Bool.noConfusion h
  | a :: l, h => by
    have h' : (!memB a l && distB l) = false := h
    cases hm : memB a l with
    | true =>
      have ha := mem_of_memB hm
      exact ⟨0, idx l a + 1, Nat.zero_lt_succ _, Nat.succ_lt_succ (idx_lt ha), (nth_idx ha).symm⟩
    | false =>
      rw [hm] at h'
      obtain ⟨i, j, hij, hj, e⟩ := distB_rep l h'
      exact ⟨i + 1, j + 1, Nat.succ_lt_succ hij, Nat.succ_lt_succ hj, e⟩

theorem distB_of_dist : ∀ (l : List Nat), Dist l → distB l = true
  | [], _ => rfl
  | a :: l, ⟨h1, h2⟩ => by
    show (!memB a l && distB l) = true
    cases hm : memB a l with
    | true => exact absurd rfl (h1 a (mem_of_memB hm))
    | false => rw [distB_of_dist l h2]; rfl

variable {R : Type} (K : CRing R)

theorem sel_zero (n : Nat) (l : List Nat) (hl : l.length = n) (h : distB l = false) :
    det K n (selR (idM K) l) = K.zero := by
  obtain ⟨i, j, hij, hj, e⟩ := distB_rep l h
  rw [hl] at hj
  exact LibDetRowOp.det_eq_rows' K n _ i j (Nat.ne_of_lt hij) (Nat.lt_trans hij hj) hj
    (fun c => by show idM K (nth l i) c = idM K (nth l j) c; rw [e])

def sig (n : Nat) (l : List Nat) : List Nat := cond (distB l) (invL l n) l

theorem sig_mem (n : Nat) (l : List Nat) (hl : l ∈ choices n n) : sig n l ∈ choices n n := by
  unfold sig
  cases hb : distB l with
  | false => exact hl
  | true =>
    have hp : IsPerm n l := ⟨len_choices n n l hl, LibDetMul.vals_choices n n l hl, distB_sound l hb⟩
    have hq := invL_perm hp
    exact mem_choices n n _ hq.1 hq.2.1

theorem sig_sig (n : Nat) (l : List Nat) (hl : l ∈ choices n n) : sig n (sig n l) = l := by
  unfold sig
  cases hb : distB l with
  | false => show cond (distB l) (invL l n) l = l; rw [hb]; rfl
  | true =>
    have hp : IsPerm n l := ⟨len_choices n n l hl, LibDetMul.vals_choices n n l hl, distB_sound l hb⟩
    have hq := invL_perm hp
    show cond (distB (invL l n)) (invL (invL l n) n) (invL l n) = l
    rw [distB_of_dist _ hq.2.2, invL_invL hp]; rfl

/-- **det Aᵀ = det A.** -/
theorem det_trans (n : Nat) (A : Nat → Nat → R) : det K n (LibMat.trans A) = det K n A := by
  let C := choices n n
  let d : List Nat → R := fun l => det K n (selR (idM K) l)
  let G : List Nat → R := fun l => K.mul (prodA K A l) (d l)
  have eA : det K n A = sum (toSemi K) G C := by
    rw [← det_ext K n (mmul (toSemi K) n A (idM K)) A (fun i j _ hj => mmul_ident_r (toSemi K) n A i hj), det_mul_expand]
    apply sum_ext_mem (toSemi K); intro l hl
    show _ = K.mul (prodA K A l) (det K n (selR (idM K) l))
    rw [LibDetMul.rowsC_sel K n (idM K) l (len_choices n n l hl)]
  have eT : det K n (LibMat.trans A) = sum (toSemi K) (fun l => G (sig n l)) C := by
    show det K n (fun i j => A j i) = _
    rw [← det_ext K n (mmul (toSemi K) n (fun i j => A j i) (idM K)) (fun i j => A j i) (fun i j _ hj => mmul_ident_r (toSemi K) n _ i hj),
      det_mul_expand K n (fun i j => A j i) (idM K)]
    apply sum_ext_mem (toSemi K); intro l hl
    have hlen := len_choices n n l hl
    rw [LibDetMul.rowsC_sel K n (idM K) l hlen]
    have hT : prodA K (fun i j => A j i) l = prodT K A l := by rw [prodA_rng]; rfl
    show K.mul (prodA K (fun i j => A j i) l) (d l) = G (sig n l)
    rw [hT]
    unfold sig
    cases hb : distB l with
    | false =>
      show K.mul (prodT K A l) (d l) = K.mul (prodA K A l) (d l)
      show K.mul _ (det K n (selR (idM K) l)) = K.mul _ (det K n (selR (idM K) l))
      rw [sel_zero K n l hlen hb]; lib_ring
    | true =>
      have hp : IsPerm n l := ⟨hlen, LibDetMul.vals_choices n n l hl, distB_sound l hb⟩
      show K.mul (prodT K A l) (det K n (selR (idM K) l)) = K.mul (prodA K A (invL l n)) (det K n (selR (idM K) (invL l n)))
      rw [prod_perm_inv K A hp, sign_inv K n l hp]
  rw [eT, eA]
  -- Σ_{l ∈ C} G (sig l) = Σ_{x ∈ map sig C} G x = Σ_C G
  rw [← sum_map (toSemi K) G (sig n) C]
  refine LibCharOrth.sum_dist_eq K G (C.map (sig n)) C ?_ (dist_choices n n) ?_ ?_
  · exact dist_map' (sig n) C (dist_choices n n) (fun x y hx hy e => by
      rw [← sig_sig n x hx, ← sig_sig n y hy, e])
  · intro x hx
    obtain ⟨l, hl, e⟩ := mem_map_inv (sig n) hx
    rw [← e]; exact sig_mem n l hl
  · intro x hx
    rw [← sig_sig n x hx]
    exact LibFFInst.mem_map_of (sig n) (sig_mem n x hx)

end LibDetTrans

#print axioms LibDetTrans.distB_rep
#print axioms LibDetTrans.sel_zero
#print axioms LibDetTrans.det_trans

#print axioms LibDetTrans.distB_sound
#print axioms LibDetTrans.distB_of_dist
#print axioms LibDetTrans.sig_mem
#print axioms LibDetTrans.sig_sig
