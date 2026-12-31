/-
  lib/Dissect3.lean — T46 shared library (G1096): 3-dissection of a sum of an even function over an integer window.

    dissect3_even   f(−x) = f(x), Supp f (3n+3):
                    Σ_{|x|≤3n+3} f x = Σ_{|m|≤n+1} f(3m) + 2·Σ_{|m|≤n+1} f(3m+1)
    phi_dissect3    φ(q) = φ(q⁹) + 2·Σ_m q^{(3m+1)²}   (f = q^{x²}, truncated)
  (ZSplit.zs_mod3; the class 3m+2 is the class 3m'+1 under m ↦ −m−1.) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Eta27Red

namespace LibDissect3
open DetChain LibRing LibSum LibSemi LibInt LibZSum LibZSplit LibQuintTerm

variable {R : Type} (K : CRing R)

theorem dissect3_even (f : Int → R) (hev : ∀ x, f (-x) = f x) (N : Nat) (hS : Supp K f (3 * N)) :
    zs K f (3 * (N + 1)) = K.add (zs K (fun m => f (3 * m)) (N + 1)) (K.add (zs K (fun m => f (3 * m + 1)) (N + 1)) (zs K (fun m => f (3 * m + 1)) (N + 1))) := by
  have hS' : Supp K f (3 * (N + 1)) := by
    have := supp_mono K f (3 * N) 3 hS
    rw [show 3 * N + 3 = 3 * (N + 1) by lib_nat] at this; exact this
  rw [zs_mod3 K f (N + 1) hS']
  let g : Int → R := fun m => f (3 * m + 1)
  have hg : Supp K g N := fun i => ⟨by
      show f (3 * Int.ofNat (N + 1 + i) + 1) = K.zero
      rw [show 3 * Int.ofNat (N + 1 + i) + 1 = Int.ofNat (3 * N + 1 + (3 * i + 3)) by
        show 3 * (Int.ofNat N + 1 + Int.ofNat i) + 1 = 3 * Int.ofNat N + 1 + (3 * Int.ofNat i + 3); lib_int]
      exact (hS (3 * i + 3)).1,
    by
      show f (3 * - Int.ofNat (N + 1 + i) + 1) = K.zero
      rw [show 3 * - Int.ofNat (N + 1 + i) + 1 = - Int.ofNat (3 * N + 1 + (3 * i + 1)) by
        show 3 * -(Int.ofNat N + 1 + Int.ofNat i) + 1 = -(3 * Int.ofNat N + 1 + (3 * Int.ofNat i + 1)); lib_int]
      exact (hS (3 * i + 1)).2⟩
  have h2 : zs K (fun m => f (3 * m + 2)) (N + 1) = zs K g (N + 1) := by
    rw [← zs_neg K (fun m => f (3 * m + 2)) (N + 1), zs_extend K g N 1 hg, ← zs_shift_neg K g N 1 0 hg]
    unfold zs
    exact sum_ext (toSemi K) _ _ (fun i => by
      show f (3 * -(Int.ofNat i - Int.ofNat (N + 1)) + 2) = f (3 * (Int.ofNat i - Int.ofNat (N + (1 + 0)) - Int.ofNat 1) + 1)
      rw [← hev (3 * (Int.ofNat i - Int.ofNat (N + (1 + 0)) - Int.ofNat 1) + 1)]
      exact congrArg f (by show _ = -(3 * (Int.ofNat i - (Int.ofNat N + (1 + 0)) - 1) + 1); show 3 * -(Int.ofNat i - (Int.ofNat N + 1)) + 2 = _; lib_int)) _
  rw [h2]
  show K.add (K.add (zs K (fun t => f (3 * t)) (N + 1)) (zs K (fun t => f (3 * t + 1)) (N + 1))) (zs K (fun t => f (3 * t + 1)) (N + 1)) = _
  lib_ring

theorem sqN_neg (x : Int) : sqN (-x) = sqN x := by
  apply nat_eq; rw [c_sqN, c_sqN]; lib_int

/-- φ(q) = φ(q⁹) + 2Σ_m q^{(3m+1)²}, truncated (q^e = 0 for e > r, r < 3N). -/
theorem phi_dissect3 (q : R) (r N : Nat) (hP : ∀ e, r < e → pw K q e = K.zero) (hN : r < 3 * N) :
    zs K (fun x => pw K q (sqN x)) (3 * (N + 1))
      = K.add (zs K (fun m => pw K q (sqN (3 * m))) (N + 1))
          (K.add (zs K (fun m => pw K q (sqN (3 * m + 1))) (N + 1)) (zs K (fun m => pw K q (sqN (3 * m + 1))) (N + 1))) := by
  apply dissect3_even K (fun x => pw K q (sqN x)) (fun x => by show pw K q (sqN (-x)) = pw K q (sqN x); rw [sqN_neg]) N
  intro i
  have big : r < (3 * N + 1 + i) * (3 * N + 1 + i) :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hN (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ i))) (LibQuintRegroup.le_sq' _)
  exact ⟨hP _ big, by show pw K q (sqN (- Int.ofNat (3 * N + 1 + i))) = K.zero; rw [LibQuintSplit.sqN_negOfNat]; exact hP _ big⟩

end LibDissect3

#print axioms LibDissect3.dissect3_even
#print axioms LibDissect3.phi_dissect3

#print axioms LibDissect3.sqN_neg
