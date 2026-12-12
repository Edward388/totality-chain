/-
  lang/StickConv — T53, cycle 828 (Stickelberger converse, step 2): **the exact value of Σ_x x^a (1 − x)^b past p − 1**:
  for 1 ≤ a, a + k = p − 1, l ≤ p − 2,
    Σ_x x^a (1 − x)^(k+l) = (−1)^k · (−C(k + l, k))   in 𝔽_p,
  so with ChooseFac.C_ndv (k + l < p) it is nonzero: P_t ∤ J(χ^a', χ^b') when ⟨a't/ℓ⟩ + ⟨b't/ℓ⟩ ≥ 1.
    pw_one1, listC_app (Frobenius.len_listC reused), U_app, U_top, conv
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.Stick1
import lang.ChooseFac
import lib.RingTac
import lib.Semi

namespace StickConv

open FTAChain ZMod YMChain Frobenius Stick1

theorem pw_one1 {R : Type} (K : DetChain.CRing R) : ∀ n : Nat, pw K K.one n = K.one
  | 0 => rfl
  | n + 1 => by
    show K.mul (pw K K.one n) K.one = K.one
    rw [pw_one1 K n]; lib_ring

theorem listC_app (n r : Nat) : ∀ (k m : Nat), listC n k (m + r) = listC n k m ++ listC n (k + m) r
  | k, 0 => by rw [Nat.zero_add, Nat.add_zero]; try rfl
  | k, m + 1 => by
    rw [show m + 1 + r = (m + r) + 1 by lib_nat]
    show C n k :: listC n (k + 1) (m + r) = C n k :: (listC n (k + 1) m ++ listC n (k + (m + 1)) r)
    rw [listC_app n r (k + 1) m, show k + 1 + m = k + (m + 1) by lib_nat]

variable (J : Nat)

theorem U_app (rest : List Nat) : ∀ (pre : List Nat) (e : Nat), (∀ i, i < pre.length → HasseCM.ps J (e + i) = (ring (J + 1)).zero) →
    U J e (pre ++ rest) = (ring (J + 1)).mul (pw (ring (J + 1)) ((ring (J + 1)).neg (ring (J + 1)).one) pre.length) (U J (e + pre.length) rest)
  | [], e, _ => by
    show U J e rest = (ring (J + 1)).mul (ring (J + 1)).one (U J (e + 0) rest)
    show U J e rest = (ring (J + 1)).mul (ring (J + 1)).one (U J e rest)
    lib_ring
  | c :: pre, e, h => by
    have h0 : HasseCM.ps J e = (ring (J + 1)).zero := h 0 (Nat.zero_lt_succ _)
    show U J e (c :: (pre ++ rest)) = _
    rw [U_cons, h0, U_app rest pre (e + 1) (fun i hi => by
      rw [show e + 1 + i = e + (i + 1) by lib_nat]; exact h (i + 1) (Nat.succ_lt_succ hi)),
      show e + 1 + pre.length = e + (c :: pre).length by show e + 1 + pre.length = e + (pre.length + 1); lib_nat]
    show _ = (ring (J + 1)).mul ((ring (J + 1)).mul (pw (ring (J + 1)) ((ring (J + 1)).neg (ring (J + 1)).one) pre.length)
      ((ring (J + 1)).neg (ring (J + 1)).one)) _
    lib_ring

theorem U_top (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (c : Nat) (rest : List Nat) (hl : rest.length ≤ J) :
    U J (J + 1) (c :: rest) = (ring (J + 1)).neg (nsm (ring (J + 1)) c (ring (J + 1)).one) := by
  rw [U_cons, HasseCM.ps_top J hpr, pw_one1, U_zero J rest (J + 1 + 1) (fun i hi => by
    rw [show J + 1 + 1 + i = J + 1 + (i + 1) by lib_nat]
    exact HasseCM.ps_high J hpr (i + 1) (Nat.succ_le_succ (Nat.zero_le i)) (Nat.le_trans hi hl))]
  lib_ring

/-- **Σ_x x^a (1 − x)^(k+l) = (−1)^k · (−C(k + l, k))** for 1 ≤ a, a + k = p − 1, l ≤ p − 2. -/
theorem conv (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (a k l : Nat) (ha : 1 ≤ a) (hak : a + k = J + 1) (hl : l ≤ J) :
    sumK (ring (J + 1)) (fun x => (ring (J + 1)).mul (pw (ring (J + 1)) x a)
      (pw (ring (J + 1)) ((ring (J + 1)).add ((ring (J + 1)).neg x) (ring (J + 1)).one) (k + l)))
      (CMInert.allZ (J + 1) (J + 1 + 1)) =
    (ring (J + 1)).mul (pw (ring (J + 1)) ((ring (J + 1)).neg (ring (J + 1)).one) k)
      ((ring (J + 1)).neg (nsm (ring (J + 1)) (C (k + l) k) (ring (J + 1)).one)) := by
  have pt : ∀ x : Zp (J + 1), (ring (J + 1)).mul (pw (ring (J + 1)) x a)
      (pw (ring (J + 1)) ((ring (J + 1)).add ((ring (J + 1)).neg x) (ring (J + 1)).one) (k + l)) =
      (ring (J + 1)).mul (pw (ring (J + 1)) x a) (ev (ring (J + 1)) ((ring (J + 1)).neg x) (ring (J + 1)).one (row (k + l))) := fun x => by
    rw [ev_row]
  rw [sumK_ext (ring (J + 1)) _ _ pt]
  show U J a (row (k + l)) = _
  have hrow : row (k + l) = listC (k + l) 0 k ++ (C (k + l) k :: listC (k + l) (k + 1) l) := by
    rw [row_eq, show k + l + 1 = k + (l + 1) by lib_nat, listC_app (k + l) (l + 1) 0 k, Nat.zero_add]
    try rfl
  rw [hrow, U_app J _ (listC (k + l) 0 k) a (fun i hi => by
      rw [len_listC] at hi
      exact HasseCM.ps_low J hpr (a + i) (Nat.le_trans ha (Nat.le_add_right a i))
        (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_trans (Nat.add_le_add_left hi a) (Nat.le_of_eq hak))))),
    len_listC, hak, U_top J hpr (C (k + l) k) (listC (k + l) (k + 1) l) (by rw [len_listC]; exact hl)]

theorem negone_sq {R : Type} (K : DetChain.CRing R) : ∀ k : Nat,
    K.mul (pw K (K.neg K.one) k) (pw K (K.neg K.one) k) = K.one
  | 0 => by show K.mul K.one K.one = K.one; lib_ring
  | k + 1 => by
    show K.mul (K.mul (pw K (K.neg K.one) k) (K.neg K.one)) (K.mul (pw K (K.neg K.one) k) (K.neg K.one)) = K.one
    calc K.mul (K.mul (pw K (K.neg K.one) k) (K.neg K.one)) (K.mul (pw K (K.neg K.one) k) (K.neg K.one))
        = K.mul (pw K (K.neg K.one) k) (pw K (K.neg K.one) k) := by lib_ring
      _ = K.one := negone_sq K k

/-- C(k + l, k)·1 ≠ 0 in 𝔽_p for k + l < p. -/
theorem nsm_ne (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (k l : Nat) (hkl : k + l ≤ J + 1)
    (h : nsm (ring (J + 1)) (C (k + l) k) (ring (J + 1)).one = (ring (J + 1)).zero) : False :=
  ChooseFac.C_ndv J hpr k l hkl (ZMod.md_zero_dv (J + 1) _
    ((ZMod.nsm_one_val (J + 1) (C (k + l) k)).symm.trans (congrArg Subtype.val h)))

/-- **the converse**: for 1 ≤ a, a + k = p − 1, l ≤ p − 2, Σ_x x^a (1 − x)^(k+l) ≠ 0 in 𝔽_p (P_t ∤ J). -/
theorem conv_ne (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (a k l : Nat) (ha : 1 ≤ a) (hak : a + k = J + 1)
    (hl : l ≤ J) (hkl : k + l ≤ J + 1)
    (h0 : sumK (ring (J + 1)) (fun x => (ring (J + 1)).mul (pw (ring (J + 1)) x a)
      (pw (ring (J + 1)) ((ring (J + 1)).add ((ring (J + 1)).neg x) (ring (J + 1)).one) (k + l)))
      (CMInert.allZ (J + 1) (J + 1 + 1)) = (ring (J + 1)).zero) : False := by
  rw [conv J hpr a k l ha hak hl] at h0
  apply nsm_ne J hpr k l hkl
  calc nsm (ring (J + 1)) (C (k + l) k) (ring (J + 1)).one
      = (ring (J + 1)).neg ((ring (J + 1)).mul ((ring (J + 1)).mul (pw (ring (J + 1)) ((ring (J + 1)).neg (ring (J + 1)).one) k)
          (pw (ring (J + 1)) ((ring (J + 1)).neg (ring (J + 1)).one) k))
          ((ring (J + 1)).neg (nsm (ring (J + 1)) (C (k + l) k) (ring (J + 1)).one))) := by
        rw [negone_sq]; lib_ring
    _ = (ring (J + 1)).neg ((ring (J + 1)).mul (pw (ring (J + 1)) ((ring (J + 1)).neg (ring (J + 1)).one) k)
          ((ring (J + 1)).mul (pw (ring (J + 1)) ((ring (J + 1)).neg (ring (J + 1)).one) k)
            ((ring (J + 1)).neg (nsm (ring (J + 1)) (C (k + l) k) (ring (J + 1)).one)))) := by lib_ring
    _ = (ring (J + 1)).zero := by rw [h0]; lib_ring

end StickConv

#print axioms StickConv.pw_one1
#print axioms StickConv.listC_app
#print axioms StickConv.U_app
#print axioms StickConv.U_top
#print axioms StickConv.conv
#print axioms StickConv.negone_sq
#print axioms StickConv.nsm_ne
#print axioms StickConv.conv_ne
