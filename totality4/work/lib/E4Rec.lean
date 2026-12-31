/-
  lib/E4Rec.lean — T46 shared library, cycle 627 (G396b): D₃ with a shifted identity matrix and the x⁴ coefficient of the local factor.

  Any commutative ring, mB = minor B (t+1), q t r s = d3(B_{t+1}, B_{r+1}, B_{s+1}; columns 0, r+1, s+1):
    D3_Z    D₃(Z_t, mB, 0) = (−1)^t Σ_{r<s<n} q t r s
    e4      e4 (n+1) M = e4(sh M) + M₀₀ e3(sh M) − Σ_t M₀,ₜ₊₁ Σ_{r<s} q_M t r s
    D4_e4   D₄(I, −M, 0) = e4 M,  c4_e4   c₄ = e4 (any n)
  Lean 4 core only, no axioms.
-/
import lib.D2Rows

namespace LibE4Rec
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetPoly LibDetDep LibCharLin LibCharCoef LibTwoRow LibTwoRowDet LibPermRows LibZPerm LibD2Rows

variable {R : Type} (K : CRing R)

def q (B : Nat → Nat → R) (t r s : Nat) : R :=
  d3 K (fun c => B (t + 1) c) (fun c => B (r + 1) c) (fun c => B (s + 1) c) 0 (r + 1) (s + 1)

theorem D3_Z (n t : Nat) (ht : t < n) (B : Nat → Nat → R) :
    D K 3 n (Z K t) (minor B (t + 1)) K.zero
      = K.mul (sg K t) (sum (toSemi K) (fun r => sum (toSemi K) (fun s => K.mul (indK (toSemi K) (decide (r < s))) (q K B t r s)) (rng n)) (rng n)) := by
  rw [LibDZeroRow.D_zero_row K n t 2 (Z K t) (minor B (t + 1)) ht (fun c => skip_ne K t c), D2_rows]
  unfold T2
  refine Eq.trans ?_ (mul_sum (toSemi K) (sg K t) _ _).symm
  apply sum_ext_mem (toSemi K); intro r hr
  refine Eq.trans ?_ (mul_sum (toSemi K) (sg K t) _ _).symm
  apply sum_ext_mem (toSemi K); intro s hs
  have hr' := LibBinom.mem_rng hr; have hs' := LibBinom.mem_rng hs
  show K.mul (indK (toSemi K) (decide (r < s))) _ = K.mul (sg K t) (K.mul (indK (toSemi K) (decide (r < s))) (q K B t r s))
  cases Nat.decEq r t with
  | isTrue e =>
    subst e
    rw [LibDetRow.det_row_zero K n _ r hr' (fun j => by
      cases Nat.decEq r s with
      | isTrue e' => subst e'; rw [S2_r, sr_i]; rfl
      | isFalse e' => rw [S2_i _ _ _ _ _ e', sr_i]; rfl)]
    unfold q d3
    generalize indK (toSemi K) (decide (r < s)) = d; generalize sg K r = g
    generalize B (r + 1) 0 = a0; generalize B (r + 1) (r + 1) = a1; generalize B (r + 1) (s + 1) = a2
    generalize B (s + 1) 0 = c0; generalize B (s + 1) (r + 1) = c1; generalize B (s + 1) (s + 1) = c2
    lib_ring
  | isFalse ert =>
    cases Nat.decEq s t with
    | isTrue e =>
      subst e
      rw [LibDetRow.det_row_zero K n _ s hs' (fun j => by rw [S2_r, sr_i]; rfl)]
      unfold q d3
      generalize indK (toSemi K) (decide (r < s)) = d; generalize sg K s = g
      generalize B (s + 1) 0 = a0; generalize B (s + 1) (r + 1) = a1; generalize B (s + 1) (s + 1) = a2
      generalize B (r + 1) 0 = c0; generalize B (r + 1) (r + 1) = c1; generalize B (r + 1) (s + 1) = c2
      lib_ring
    | isFalse est =>
      cases Nat.decEq r s with
      | isTrue ers =>
        subst ers; rw [decide_eq_false (Nat.lt_irrefl r)]
        show K.mul K.zero _ = K.mul (sg K t) (K.mul K.zero _); generalize sg K t = g; lib_ring
      | isFalse ers =>
        have hd : det K n (S2 (setRow (Z K t) t (minor B (t + 1) t)) r s (setRow (minor B (t + 1)) t (LibDZeroRow.zr K) r) (setRow (minor B (t + 1)) t (LibDZeroRow.zr K) s))
            = det K n (setRow (setRow (setRow (Z K t) t (minor B (t + 1) t)) r (minor B (t + 1) r)) s (minor B (t + 1) s)) :=
          det_ext K n _ _ (fun a j _ _ => by
            show setRow (setRow (setRow (Z K t) t (minor B (t + 1) t)) r (setRow (minor B (t + 1)) t (LibDZeroRow.zr K) r)) s (setRow (minor B (t + 1)) t (LibDZeroRow.zr K) s) a j = _
            cases Nat.decEq a s with
            | isTrue e => subst e; rw [sr_i, sr_i, sr_o _ _ _ _ _ est]
            | isFalse e =>
              rw [sr_o _ _ _ _ _ e, sr_o _ _ _ _ _ e]
              cases Nat.decEq a r with
              | isTrue e' => subst e'; rw [sr_i, sr_i, sr_o _ _ _ _ _ ert]
              | isFalse e' => rw [sr_o _ _ _ _ _ e', sr_o _ _ _ _ _ e'])
        rw [hd, three_row K n t r s ht hr' hs' (fun h => ert h.symm) (fun h => est h.symm) ers]
        unfold q d3
        dsimp only
        show K.mul _ (K.mul (sg K t) (K.add (K.add (K.mul (B (t + 1) (cond (Nat.blt 0 (t + 1)) 0 1)) _) _) _)) = _
        rw [show cond (Nat.blt 0 (t + 1)) 0 1 = 0 from rfl]
        show K.mul _ (K.mul (sg K t) (K.add (K.add (K.mul (B (t + 1) 0)
          (K.add (K.mul (B (r + 1) (cond (Nat.blt (cr t r) (t + 1)) (cr t r) (cr t r + 1))) (B (s + 1) (cond (Nat.blt (cr t s) (t + 1)) (cr t s) (cr t s + 1))))
            (K.neg (K.mul (B (r + 1) (cond (Nat.blt (cr t s) (t + 1)) (cr t s) (cr t s + 1))) (B (s + 1) (cond (Nat.blt (cr t r) (t + 1)) (cr t r) (cr t r + 1)))))))
          (K.neg (K.mul (B (t + 1) (cond (Nat.blt (cr t r) (t + 1)) (cr t r) (cr t r + 1)))
            (K.add (K.mul (B (r + 1) 0) (B (s + 1) (cond (Nat.blt (cr t s) (t + 1)) (cr t s) (cr t s + 1))))
              (K.neg (K.mul (B (r + 1) (cond (Nat.blt (cr t s) (t + 1)) (cr t s) (cr t s + 1))) (B (s + 1) 0)))))))
          (K.mul (B (t + 1) (cond (Nat.blt (cr t s) (t + 1)) (cr t s) (cr t s + 1)))
            (K.add (K.mul (B (r + 1) 0) (B (s + 1) (cond (Nat.blt (cr t r) (t + 1)) (cr t r) (cr t r + 1))))
              (K.neg (K.mul (B (r + 1) (cond (Nat.blt (cr t r) (t + 1)) (cr t r) (cr t r + 1))) (B (s + 1) 0))))))) = _
        rw [LibE3Rec.skip_cr t r ert, LibE3Rec.skip_cr t s est]
        generalize indK (toSemi K) (decide (r < s)) = d; generalize sg K t = g
        generalize B (t + 1) 0 = a0; generalize B (t + 1) (r + 1) = a1; generalize B (t + 1) (s + 1) = a2
        generalize B (r + 1) 0 = b0; generalize B (r + 1) (r + 1) = b1; generalize B (r + 1) (s + 1) = b2
        generalize B (s + 1) 0 = c0; generalize B (s + 1) (r + 1) = c1; generalize B (s + 1) (s + 1) = c2
        lib_ring

def Q3 (M : Nat → Nat → R) (n t : Nat) : R :=
  sum (toSemi K) (fun r => sum (toSemi K) (fun s => K.mul (indK (toSemi K) (decide (r < s))) (q K M t r s)) (rng n)) (rng n)

def e4 : Nat → (Nat → Nat → R) → R
  | 0, _ => K.zero
  | n + 1, M => K.add (K.add (e4 n (LibCharQuad.sh M)) (K.mul (M 0 0) (LibE3Rec.e3 K n (LibCharQuad.sh M))))
      (K.neg (sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (Q3 K M n t)) (rng n)))

theorem q_neg (M : Nat → Nat → R) (t r s : Nat) : q K (neg K M) t r s = K.neg (q K M t r s) := by
  unfold q d3 neg; dsimp only; lib_ring

theorem Q3_neg (M : Nat → Nat → R) (n t : Nat) : Q3 K (neg K M) n t = K.neg (Q3 K M n t) := by
  unfold Q3
  rw [← LibSum.sum_neg K]
  apply sum_ext (toSemi K); intro r
  rw [← LibSum.sum_neg K]
  apply sum_ext (toSemi K); intro s
  rw [q_neg]; generalize q K M t r s = a; generalize indK (toSemi K) (decide (r < s)) = d; lib_ring

/-- **D₄(I, −M, 0) = e4(M).** -/
theorem D4_e4 : ∀ (n : Nat) (M : Nat → Nat → R), D K 4 n (idM K) (neg K M) K.zero = e4 K n M
  | 0, _ => rfl
  | n + 1, M => by
    show sum (toSemi K) (fun j => K.mul (sg K j)
        (K.add (K.mul (K.neg (M 0 j)) (D K 3 n (minor (idM K) j) (minor (neg K M) j) K.zero))
          (K.mul (idM K 0 j) (D K 4 n (minor (idM K) j) (minor (neg K M) j) K.zero)))) (rng (n + 1)) = _
    rw [LibDetKernel.sum_split0]
    have e0a : D K 3 n (minor (idM K) 0) (minor (neg K M) 0) K.zero = K.neg (LibE3Rec.e3 K n (LibCharQuad.sh M)) :=
      (D_ext K n 3 _ (idM K) _ (neg K (LibCharQuad.sh M)) K.zero (fun r c _ _ => idM_succ K r c) (fun _ _ _ _ => rfl)).trans (LibE3Rec.D3_e3 K n _)
    have e0b : D K 4 n (minor (idM K) 0) (minor (neg K M) 0) K.zero = e4 K n (LibCharQuad.sh M) :=
      (D_ext K n 4 _ (idM K) _ (neg K (LibCharQuad.sh M)) K.zero (fun r c _ _ => idM_succ K r c) (fun _ _ _ _ => rfl)).trans (D4_e4 n _)
    have es : sum (toSemi K) (fun t => K.mul (sg K (t + 1))
        (K.add (K.mul (K.neg (M 0 (t + 1))) (D K 3 n (minor (idM K) (t + 1)) (minor (neg K M) (t + 1)) K.zero))
          (K.mul (idM K 0 (t + 1)) (D K 4 n (minor (idM K) (t + 1)) (minor (neg K M) (t + 1)) K.zero)))) (rng n)
        = K.neg (sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (Q3 K M n t)) (rng n)) := by
      rw [← LibSum.sum_neg K]
      apply sum_ext_mem (toSemi K); intro t ht
      have hz : D K 3 n (minor (idM K) (t + 1)) (minor (neg K M) (t + 1)) K.zero = K.mul (sg K t) (Q3 K (neg K M) n t) :=
        D3_Z K n t (LibBinom.mem_rng ht) (neg K M)
      rw [hz, Q3_neg, idM_zero_succ]
      have hs := LibCompanionChar.sg_sq K t
      show K.mul (K.mul (sg K t) (K.neg K.one)) _ = _
      generalize D K 4 n (minor (idM K) (t + 1)) (minor (neg K M) (t + 1)) K.zero = w
      generalize Q3 K M n t = Qv; generalize M 0 (t + 1) = b
      generalize sg K t = g at hs ⊢
      have e : K.mul (K.mul g (K.neg K.one)) (K.add (K.mul (K.neg b) (K.mul g (K.neg Qv))) (K.mul K.zero w))
          = K.neg (K.mul (K.mul g g) (K.mul b Qv)) := by lib_ring
      rw [e, hs]; lib_ring
    rw [es, e0a, e0b]
    show K.add (K.mul K.one (K.add (K.mul (K.neg (M 0 0)) (K.neg (LibE3Rec.e3 K n (LibCharQuad.sh M)))) (K.mul K.one (e4 K n (LibCharQuad.sh M))))) _
      = K.add (K.add (e4 K n (LibCharQuad.sh M)) (K.mul (M 0 0) (LibE3Rec.e3 K n (LibCharQuad.sh M))))
          (K.neg (sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (Q3 K M n t)) (rng n)))
    generalize LibE3Rec.e3 K n (LibCharQuad.sh M) = E3; generalize e4 K n (LibCharQuad.sh M) = E4; generalize M 0 0 = m
    generalize sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (Q3 K M n t)) (rng n) = Y
    lib_ring

/-- **c₄(M) = e4(M)** (any n). -/
theorem c4_e4 (n : Nat) (M : Nat → Nat → R) : LibCharPolyC.c K 4 n M = e4 K n M := by
  show K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (D K 4 n (idM K) (neg K M) K.zero) = _
  rw [D4_e4]; generalize e4 K n M = e; lib_ring

end LibE4Rec

#print axioms LibE4Rec.D3_Z
#print axioms LibE4Rec.D4_e4
#print axioms LibE4Rec.c4_e4

#print axioms LibE4Rec.q_neg
#print axioms LibE4Rec.Q3_neg
