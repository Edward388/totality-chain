/-
  lib/CharCoef.lean — T46 shared library, cycle 615 (G364, G365): coefficients of the local-factor polynomial.

  Any commutative ring (DetPoly.D, det(A + xB) = Σ_{k≤n} x^k D_k(A, B, 0)), neg M = −M:
    D_ext       equal within range ⇒ equal D_k
    D1_dq       D_1 = DetPert.dq
    D1_id       D_1(I, B, 0) = tr B
    D1_shift    i < n: D_1(minor I (i+1), minor B (i+1), 0) = (−1)^i B_{i+1,0}
    D2_e2       D_2(I, −M, 0) = e₂(M)        (agrees exactly with the recursive e₂ of CharQuad)
    D_top       D_n(A, B, 0) = det B
    char_poly   det(I − xM) = Σ_{k≤n} x^k D_k(I, −M, 0),  D_0 = 1, D_1 = −tr M, D_2 = e₂ M, D_n = det(−M)
  Lean 4 core only, no axioms.
-/
import lib.ShiftDet

namespace LibCharCoef
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetPert LibDetPoly LibDetDep LibCharLin LibCharQuad

variable {R : Type} (K : CRing R)

def neg (M : Nat → Nat → R) : Nat → Nat → R := fun a b => K.neg (M a b)

theorem D_ext : ∀ (n k : Nat) (A A' B B' : Nat → Nat → R) (x : R),
    (∀ i j, i < n → j < n → A i j = A' i j) → (∀ i j, i < n → j < n → B i j = B' i j) →
    D K k n A B x = D K k n A' B' x
  | n, 0, A, A', B, B', x, hA, hB => by
    rw [D_zero, D_zero]
    exact det_ext K n _ _ (fun i j hi hj => by
      show K.add (A i j) (K.mul x (B i j)) = K.add (A' i j) (K.mul x (B' i j)); rw [hA i j hi hj, hB i j hi hj])
  | 0, _ + 1, _, _, _, _, _, _, _ => rfl
  | n + 1, k + 1, A, A', B, B', x, hA, hB => by
    show sum (toSemi K) (fun j => K.mul (sg K j)
        (K.add (K.mul (B 0 j) (D K k n (minor A j) (minor B j) x)) (K.mul (A 0 j) (D K (k + 1) n (minor A j) (minor B j) x)))) (rng (n + 1))
      = sum (toSemi K) (fun j => K.mul (sg K j)
        (K.add (K.mul (B' 0 j) (D K k n (minor A' j) (minor B' j) x)) (K.mul (A' 0 j) (D K (k + 1) n (minor A' j) (minor B' j) x)))) (rng (n + 1))
    apply sum_ext_mem (toSemi K); intro j hj
    have hj' := LibBinom.mem_rng hj
    have mA : ∀ r c, r < n → c < n → minor A j r c = minor A' j r c := fun r c hr hc =>
      hA _ _ (Nat.succ_lt_succ hr) (LibDqId.skip_lt n j c hc)
    have mB : ∀ r c, r < n → c < n → minor B j r c = minor B' j r c := fun r c hr hc =>
      hB _ _ (Nat.succ_lt_succ hr) (LibDqId.skip_lt n j c hc)
    rw [D_ext n k _ _ _ _ x mA mB, D_ext n (k + 1) _ _ _ _ x mA mB, hA 0 j (Nat.succ_pos n) hj', hB 0 j (Nat.succ_pos n) hj']

theorem D1_dq : ∀ (n : Nat) (A B : Nat → Nat → R) (x : R), D K 1 n A B x = dq K n A B x
  | 0, _, _, _ => rfl
  | n + 1, A, B, x => by
    show sum (toSemi K) (fun j => K.mul (sg K j)
        (K.add (K.mul (B 0 j) (D K 0 n (minor A j) (minor B j) x)) (K.mul (A 0 j) (D K 1 n (minor A j) (minor B j) x)))) (rng (n + 1))
      = sum (toSemi K) (fun j => K.mul (sg K j)
        (K.add (K.mul (B 0 j) (det K n (minor (pl K A B x) j))) (K.mul (A 0 j) (dq K n (minor A j) (minor B j) x)))) (rng (n + 1))
    exact sum_ext (toSemi K) _ _ (fun j => by rw [D_zero, D1_dq n]; rfl) _

theorem D1_id (n : Nat) (B : Nat → Nat → R) : D K 1 n (idM K) B K.zero = trace (toSemi K) n B := by
  rw [D1_dq]; exact LibDqId.dq_id K n B

theorem skip_ne (i k : Nat) : idM K (i + 1) (cond (Nat.blt k (i + 1)) k (k + 1)) = K.zero := by
  show indK (toSemi K) (decide (i + 1 = cond (Nat.blt k (i + 1)) k (k + 1))) = K.zero
  cases h : Nat.blt k (i + 1)
  · have hk : i + 1 ≤ k := Nat.le_of_not_lt (fun h2 => by rw [LibDetAlt.blt_true h2] at h; exact Bool.noConfusion h)
    show indK (toSemi K) (decide (i + 1 = k + 1)) = K.zero
    rw [decide_eq_false (fun (e : i + 1 = k + 1) => by
      have e' : i = k := Nat.succ.inj e
      rw [e'] at hk; exact Nat.not_succ_le_self k hk)]; rfl
  · have hk : k < i + 1 := Nat.lt_of_not_le (fun h2 => by rw [LibDetAlt.blt_false h2] at h; exact Bool.noConfusion h)
    show indK (toSemi K) (decide (i + 1 = k)) = K.zero
    rw [decide_eq_false (fun (e : i + 1 = k) => Nat.lt_irrefl _ (e ▸ hk))]; rfl

theorem D1_shift (n i : Nat) (hi : i < n) (B : Nat → Nat → R) :
    D K 1 n (minor (idM K) (i + 1)) (minor B (i + 1)) K.zero = K.mul (sg K i) (B (i + 1) 0) := by
  rw [D1_dq, LibDqRows.dq_zero_row K n _ _ i hi (fun k => skip_ne K i k), LibShiftDet.shift_det K i n _ hi]
  rfl

/-- **D_2(I, −M, 0) = e₂(M).** -/
theorem D2_e2 : ∀ (n : Nat) (M : Nat → Nat → R), D K 2 n (idM K) (neg K M) K.zero = e2 K n M
  | 0, _ => rfl
  | n + 1, M => by
    show sum (toSemi K) (fun j => K.mul (sg K j)
        (K.add (K.mul (K.neg (M 0 j)) (D K 1 n (minor (idM K) j) (minor (neg K M) j) K.zero))
          (K.mul (idM K 0 j) (D K 2 n (minor (idM K) j) (minor (neg K M) j) K.zero)))) (rng (n + 1))
      = K.add (K.add (e2 K n (sh M)) (K.mul (M 0 0) (trace (toSemi K) n (sh M))))
          (K.neg (sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (M (t + 1) 0)) (rng n)))
    rw [LibDetKernel.sum_split0]
    have e0a : D K 1 n (minor (idM K) 0) (minor (neg K M) 0) K.zero = K.neg (trace (toSemi K) n (sh M)) := by
      refine Eq.trans (D_ext K n 1 _ (idM K) _ (neg K (sh M)) K.zero (fun r c _ _ => idM_succ K r c) (fun _ _ _ _ => rfl)) ?_
      rw [D1_id]
      exact LibSum.sum_neg K _ _
    have e0b : D K 2 n (minor (idM K) 0) (minor (neg K M) 0) K.zero = e2 K n (sh M) := by
      refine Eq.trans (D_ext K n 2 _ (idM K) _ (neg K (sh M)) K.zero (fun r c _ _ => idM_succ K r c) (fun _ _ _ _ => rfl)) ?_
      exact D2_e2 n (sh M)
    have es : sum (toSemi K) (fun t => K.mul (sg K (t + 1))
        (K.add (K.mul (K.neg (M 0 (t + 1))) (D K 1 n (minor (idM K) (t + 1)) (minor (neg K M) (t + 1)) K.zero))
          (K.mul (idM K 0 (t + 1)) (D K 2 n (minor (idM K) (t + 1)) (minor (neg K M) (t + 1)) K.zero)))) (rng n)
        = K.neg (sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (M (t + 1) 0)) (rng n)) := by
      rw [← LibSum.sum_neg K]
      apply sum_ext_mem (toSemi K); intro t ht
      rw [D1_shift K n t (LibBinom.mem_rng ht), idM_zero_succ]
      have hs := LibCompanionChar.sg_sq K t
      show K.mul (K.mul (sg K t) (K.neg K.one)) (K.add (K.mul (K.neg (M 0 (t + 1))) (K.mul (sg K t) (K.neg (M (t + 1) 0)))) (K.mul K.zero _)) = _
      generalize D K 2 n (minor (idM K) (t + 1)) (minor (neg K M) (t + 1)) K.zero = q
      generalize M 0 (t + 1) = a; generalize M (t + 1) 0 = b
      generalize sg K t = s at hs ⊢
      have e : K.mul (K.mul s (K.neg K.one)) (K.add (K.mul (K.neg a) (K.mul s (K.neg b))) (K.mul K.zero q))
          = K.neg (K.mul (K.mul s s) (K.mul a b)) := by lib_ring
      rw [e, hs]; lib_ring
    rw [es, e0a, e0b]
    show K.add (K.mul K.one (K.add (K.mul (K.neg (M 0 0)) (K.neg (trace (toSemi K) n (sh M)))) (K.mul K.one (e2 K n (sh M))))) _ = _
    generalize trace (toSemi K) n (sh M) = T; generalize e2 K n (sh M) = E
    generalize sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (M (t + 1) 0)) (rng n) = S
    generalize M 0 0 = m
    lib_ring

/-- **D_n(A, B, 0) = det B.** -/
theorem D_top : ∀ (n : Nat) (A B : Nat → Nat → R), D K n n A B K.zero = det K n B
  | 0, _, _ => rfl
  | n + 1, A, B => by
    show sum (toSemi K) (fun j => K.mul (sg K j)
        (K.add (K.mul (B 0 j) (D K n n (minor A j) (minor B j) K.zero)) (K.mul (A 0 j) (D K (n + 1) n (minor A j) (minor B j) K.zero)))) (rng (n + 1))
      = sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (B 0 j)) (det K n (minor B j))) (rng (n + 1))
    exact sum_ext (toSemi K) _ _ (fun j => by
      rw [D_top n, D_vanish K n (n + 1) _ _ K.zero (Nat.lt_succ_self n)]
      generalize det K n (minor B j) = d; generalize sg K j = s; lib_ring) _

/-- **det(I − xM) = Σ_{k≤n} x^k D_k(I, −M, 0).** -/
theorem char_poly (n : Nat) (M : Nat → Nat → R) (x : R) :
    det K n (LibEulerSum.imx K M x) = sum (toSemi K) (fun k => K.mul (pw K x k) (D K k n (idM K) (neg K M) K.zero)) (rng (n + 1)) := by
  rw [← det_poly]
  exact det_ext K n _ _ (fun i j _ _ => by
    show K.add (idM K i j) (K.neg (K.mul x (M i j))) = K.add (idM K i j) (K.mul x (K.neg (M i j)))
    generalize idM K i j = a; lib_ring)

end LibCharCoef

#print axioms LibCharCoef.D1_id
#print axioms LibCharCoef.D1_shift
#print axioms LibCharCoef.D2_e2
#print axioms LibCharCoef.D_top
#print axioms LibCharCoef.char_poly

#print axioms LibCharCoef.D_ext
#print axioms LibCharCoef.D1_dq
#print axioms LibCharCoef.skip_ne
