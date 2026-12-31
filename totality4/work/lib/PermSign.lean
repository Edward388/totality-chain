/-
  lib/PermSign.lean — T46 shared library, cycle 328 (G10-3): determinant of permutation matrices.

    dist_swap        swapping neighbours in a duplicate-free list keeps it duplicate-free
    sign_pm          permutation l ⇒ det(I_l) = 1 ∨ det(I_l) = −1        (sorting induction, same fuel as DetSel)
    sel_inv          selR (I_{l⁻¹}) l = I    (row by row)
    sign_inv         permutation l ⇒ det(I_{l⁻¹}) = det(I_l)             (product is 1, both ±1)
  Lean 4 core only, no axioms.
-/
import lib.PermInvList

namespace LibPermSign
open DetChain LibRing LibSum LibSemi LibDet LibDetExpand LibDetPermList LibDetAlt3 LibDetSel LibPermInv LibPoly

theorem dist_swap : ∀ (l : List Nat) (i : Nat), Dist l → Dist (swapAt l i)
  | [], _, h => h
  | [_], _, h => h
  | a :: b :: l, 0, ⟨h1, h2, h3⟩ => by
    show Dist (b :: a :: l)
    refine ⟨fun x hx e => ?_, fun x hx e => h1 x (.tail _ hx) e, h3⟩
    cases hx with
    | head => exact h1 b (.head _) e.symm |> fun h => h
    | tail _ hx' => exact h2 x hx' e
  | a :: b :: l, i + 1, ⟨h1, h2⟩ => by
    show Dist (a :: swapAt (b :: l) i)
    exact ⟨fun x hx e => h1 x (LibDetSel.mem_swap (b :: l) i hx) e, dist_swap (b :: l) i h2⟩

theorem swap_perm {n : Nat} {l : List Nat} (hp : IsPerm n l) (i : Nat) : IsPerm n (swapAt l i) :=
  ⟨by rw [len_swap]; exact hp.1, fun x hx => hp.2.1 x (LibDetSel.mem_swap l i hx), dist_swap l i hp.2.2⟩

variable {R : Type} (K : CRing R)

/-- **The determinant of a permutation matrix is ±1.** -/
theorem sign_pm (n : Nat) : ∀ (f : Nat) (l : List Nat), IsPerm n l → n * n * n < wsum l 0 + f →
    det K n (selR (idM K) l) = K.one ∨ det K n (selR (idM K) l) = K.neg K.one
  | 0, l, hp, hf => by
    exfalso
    have := wsum_le n l 0 hp.2.1
    rw [hp.1, show (0 + n) * n * n = n * n * n by lib_nat] at this
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hf (by show wsum l 0 + 0 ≤ n * n * n; exact this))
  | f + 1, l, hp, hf => by
    cases search_desc l n with
    | inl hinc =>
      have hid := incr_id n l hp.1 hp.2.1 hinc
      left
      rw [det_ext K n (selR (idM K) l) (idM K) (fun i j hi _ => by show idM K (nth l i) j = idM K i j; rw [hid i hi]), det_ident]
    | inr hd =>
      obtain ⟨i, hi, hle⟩ := hd
      have hil : i + 1 < l.length := by rw [hp.1]; exact hi
      cases Nat.eq_or_lt_of_le hle with
      | inl e =>
        exfalso
        -- a permutation cannot have equal neighbours
        have := idx_nth l i hp.2.2 (Nat.lt_trans (Nat.lt_succ_self i) hil)
        have h2 := idx_nth l (i + 1) hp.2.2 hil
        rw [e] at h2
        rw [h2] at this; exact Nat.succ_ne_self i this
      | inr lt =>
        have hw : wsum (swapAt l i) 0 + nth l (i + 1) = wsum l 0 + nth l i := wsum_swap l i 0 hil
        have hf' : n * n * n < wsum (swapAt l i) 0 + f := by
          have : wsum l 0 + 1 ≤ wsum (swapAt l i) 0 := by
            apply LibQuartHasse.le_cancel_l (nth l (i + 1))
            rw [show nth l (i + 1) + (wsum l 0 + 1) = wsum l 0 + (nth l (i + 1) + 1) by lib_nat,
              show nth l (i + 1) + wsum (swapAt l i) 0 = wsum l 0 + nth l i by rw [← hw]; lib_nat]
            exact Nat.add_le_add_left lt _
          exact Nat.lt_of_lt_of_le hf (by
            show wsum l 0 + (f + 1) ≤ wsum (swapAt l i) 0 + f
            rw [show wsum l 0 + (f + 1) = (wsum l 0 + 1) + f by lib_nat]; exact Nat.add_le_add_right this f)
        have ih := sign_pm n f (swapAt l i) (swap_perm hp i) hf'
        have hI := sel_swap K (idM K) l i hil n
        rw [det_swap_adj K _ n i hi] at hI
        rw [hI]
        cases ih with
        | inl e => right; rw [e]
        | inr e => left; rw [e]; lib_ring

theorem fuel_ok (n : Nat) (l : List Nat) : n * n * n < wsum l 0 + (n * n * n + 1) :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_left _ _)

/-- **det(I_{l⁻¹}) = det(I_l).** -/
theorem sign_inv (n : Nat) (l : List Nat) (hp : IsPerm n l) :
    det K n (selR (idM K) (invL l n)) = det K n (selR (idM K) l) := by
  have hq := invL_perm hp
  have hprod : K.mul (det K n (selR (idM K) l)) (det K n (selR (idM K) (invL l n))) = K.one := by
    have e := det_sel K n (selR (idM K) (invL l n)) (n * n * n + 1) l hp.1 hp.2.1 (fuel_ok n l)
    rw [← e, ← det_ident K n]
    exact det_ext K n _ _ (fun i j hi _ => by
      show idM K (nth (invL l n) (nth l i)) j = idM K i j
      rw [nth_invL_nth hp hi])
  rcases sign_pm K n (n * n * n + 1) l hp (fuel_ok n l) with ha | ha <;>
  rcases sign_pm K n (n * n * n + 1) (invL l n) hq (fuel_ok n _) with hb | hb <;>
  rw [ha, hb] <;> rw [ha, hb] at hprod
  · exact (show K.neg K.one = K.mul K.one (K.neg K.one) by lib_ring).trans hprod
  · exact ((show K.neg K.one = K.mul (K.neg K.one) K.one by lib_ring).trans hprod).symm

end LibPermSign

#print axioms LibPermSign.dist_swap
#print axioms LibPermSign.sign_pm
#print axioms LibPermSign.sign_inv

#print axioms LibPermSign.swap_perm
#print axioms LibPermSign.fuel_ok
