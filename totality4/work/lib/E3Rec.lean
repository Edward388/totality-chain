/-
  lib/E3Rec.lean — T46 shared library, cycle 616 (G374c): the x³ coefficient of the local factor (general n).

  Any commutative ring, sh M = lower right block, b_t = M₀,ₜ₊₁, c_t = Mₜ₊₁,₀:
    D2_Z      D_2(Z_t, minor B (t+1), 0) = (−1)^t (B_{t+1,0} tr(sh B) − Σ_r B_{t+1,r+1} B_{r+1,0})
    D3_rec    first-row recursion for D_3(I, B, 0)
    e3        e3 (n+1) M = e3(sh M) + M₀₀ e₂(sh M) − Σ_t b_t (c_t tr(sh M) − Σ_r (sh M)_{tr} c_r)
    D3_e3     D_3(I, −M, 0) = −e3 M,   hence CharPolyC.c 3 n M = e3 n M
  Lean 4 core only, no axioms.
-/
import lib.TwoRowDet

namespace LibE3Rec
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetDep LibCharLin LibCharQuad LibDetPoly LibCharCoef LibTwoRow LibTwoRowDet

variable {R : Type} (K : CRing R)

theorem skip_cr (t r : Nat) (h : r ≠ t) : cond (Nat.blt (cr t r) (t + 1)) (cr t r) (cr t r + 1) = r + 1 := by
  unfold cr
  cases hb : Nat.blt r t
  · have hl : t < r := Nat.lt_of_le_of_ne (bf hb) (fun e => h e.symm)
    show cond (Nat.blt r (t + 1)) r (r + 1) = r + 1
    rw [LibDetAlt.blt_false (Nat.succ_le_of_lt hl)]; rfl
  · show cond (Nat.blt (r + 1) (t + 1)) (r + 1) (r + 1 + 1) = r + 1
    rw [LibDetAlt.blt_true (Nat.succ_lt_succ (bt hb))]; rfl

theorem D2_Z (n t : Nat) (ht : t < n) (B : Nat → Nat → R) :
    D K 2 n (Z K t) (minor B (t + 1)) K.zero
      = K.mul (sg K t) (K.add (K.mul (B (t + 1) 0) (trace (toSemi K) n (sh B)))
          (K.neg (sum (toSemi K) (fun r => K.mul (B (t + 1) (r + 1)) (B (r + 1) 0)) (rng n)))) := by
  rw [LibDZeroRow.D_zero_row K n t 1 (Z K t) (minor B (t + 1)) ht (fun c => skip_ne K t c), D1_dq, LibDqRows.dq_rows]
  have hpt : ∀ r, r ∈ rng n →
      det K n (setRow (setRow (Z K t) t (minor B (t + 1) t)) r (setRow (minor B (t + 1)) t (LibDZeroRow.zr K) r))
        = K.mul (sg K t) (K.add (K.mul (B (t + 1) 0) (B (r + 1) (r + 1))) (K.neg (K.mul (B (t + 1) (r + 1)) (B (r + 1) 0)))) := by
    intro r hr
    have hr' := LibBinom.mem_rng hr
    cases Nat.decEq r t with
    | isTrue e =>
      subst e
      rw [LibDetRow.det_row_zero K n _ r hr' (fun j => by rw [sr_i, sr_i]; rfl)]
      generalize sg K r = s; generalize B (r + 1) 0 = a; generalize B (r + 1) (r + 1) = b; lib_ring
    | isFalse e =>
      have hd : det K n (setRow (setRow (Z K t) t (minor B (t + 1) t)) r (setRow (minor B (t + 1)) t (LibDZeroRow.zr K) r))
          = det K n (S2 (Z K t) t r (minor B (t + 1) t) (minor B (t + 1) r)) :=
        det_ext K n _ _ (fun ρ j _ _ => by
          cases Nat.decEq ρ r with
          | isTrue e' => subst e'; rw [sr_i, S2_r, sr_o _ _ _ _ _ e]
          | isFalse e' => rw [sr_o _ _ _ _ _ e']; show _ = setRow (setRow (Z K t) t (minor B (t + 1) t)) r (minor B (t + 1) r) ρ j; rw [sr_o _ _ _ _ _ e'])
      rw [hd, two_row K n t r ht hr' e]
      show K.mul (sg K t) (K.add (K.mul (B (t + 1) 0) (B (r + 1) (cond (Nat.blt (cr t r) (t + 1)) (cr t r) (cr t r + 1))))
          (K.neg (K.mul (B (t + 1) (cond (Nat.blt (cr t r) (t + 1)) (cr t r) (cr t r + 1))) (B (r + 1) 0)))) = _
      rw [skip_cr t r e]
  rw [sum_ext_mem (toSemi K) _ _ _ hpt]
  refine Eq.trans (mul_sum (toSemi K) (sg K t) _ _).symm ?_
  refine congrArg (K.mul (sg K t)) ?_
  refine Eq.trans (LibSum.sum_add (toSemi K) _ _ _) ?_
  rw [LibSum.sum_neg K]
  exact congrArg (fun z => K.add z _) (mul_sum (toSemi K) (B (t + 1) 0) (fun r => B (r + 1) (r + 1)) _).symm

def e3 : Nat → (Nat → Nat → R) → R
  | 0, _ => K.zero
  | n + 1, M => K.add (K.add (e3 n (sh M)) (K.mul (M 0 0) (e2 K n (sh M))))
      (K.neg (sum (toSemi K) (fun t => K.mul (M 0 (t + 1))
        (K.add (K.mul (M (t + 1) 0) (trace (toSemi K) n (sh M)))
          (K.neg (sum (toSemi K) (fun r => K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)) (rng n))))) (rng n)))

theorem D3_e3 : ∀ (n : Nat) (M : Nat → Nat → R), D K 3 n (idM K) (neg K M) K.zero = K.neg (e3 K n M)
  | 0, _ => by show K.zero = K.neg K.zero; lib_ring
  | n + 1, M => by
    show sum (toSemi K) (fun j => K.mul (sg K j)
        (K.add (K.mul (K.neg (M 0 j)) (D K 2 n (minor (idM K) j) (minor (neg K M) j) K.zero))
          (K.mul (idM K 0 j) (D K 3 n (minor (idM K) j) (minor (neg K M) j) K.zero)))) (rng (n + 1)) = _
    rw [LibDetKernel.sum_split0]
    have e0a : D K 2 n (minor (idM K) 0) (minor (neg K M) 0) K.zero = e2 K n (sh M) :=
      (D_ext K n 2 _ (idM K) _ (neg K (sh M)) K.zero (fun r c _ _ => idM_succ K r c) (fun _ _ _ _ => rfl)).trans (D2_e2 K n (sh M))
    have e0b : D K 3 n (minor (idM K) 0) (minor (neg K M) 0) K.zero = K.neg (e3 K n (sh M)) :=
      (D_ext K n 3 _ (idM K) _ (neg K (sh M)) K.zero (fun r c _ _ => idM_succ K r c) (fun _ _ _ _ => rfl)).trans (D3_e3 n (sh M))
    have htr : trace (toSemi K) n (sh (neg K M)) = K.neg (trace (toSemi K) n (sh M)) := LibSum.sum_neg K _ _
    have es : sum (toSemi K) (fun t => K.mul (sg K (t + 1))
        (K.add (K.mul (K.neg (M 0 (t + 1))) (D K 2 n (minor (idM K) (t + 1)) (minor (neg K M) (t + 1)) K.zero))
          (K.mul (idM K 0 (t + 1)) (D K 3 n (minor (idM K) (t + 1)) (minor (neg K M) (t + 1)) K.zero)))) (rng n)
        = sum (toSemi K) (fun t => K.mul (M 0 (t + 1))
          (K.add (K.mul (M (t + 1) 0) (trace (toSemi K) n (sh M)))
            (K.neg (sum (toSemi K) (fun r => K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)) (rng n))))) (rng n) := by
      apply sum_ext_mem (toSemi K); intro t ht
      have ht' := LibBinom.mem_rng ht
      have hz := D2_Z K n t ht' (neg K M)
      have hin : sum (toSemi K) (fun r => K.mul (neg K M (t + 1) (r + 1)) (neg K M (r + 1) 0)) (rng n)
          = sum (toSemi K) (fun r => K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)) (rng n) :=
        sum_ext (toSemi K) _ _ (fun r => by show K.mul (K.neg (M (t + 1) (r + 1))) (K.neg (M (r + 1) 0)) = _; generalize M (t + 1) (r + 1) = a; generalize M (r + 1) 0 = b; lib_ring) _
      rw [htr, hin] at hz
      have hz' : D K 2 n (minor (idM K) (t + 1)) (minor (neg K M) (t + 1)) K.zero
          = K.mul (sg K t) (K.add (K.mul (K.neg (M (t + 1) 0)) (K.neg (trace (toSemi K) n (sh M))))
              (K.neg (sum (toSemi K) (fun r => K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)) (rng n)))) := hz
      rw [hz', idM_zero_succ]
      have hs := LibCompanionChar.sg_sq K t
      show K.mul (K.mul (sg K t) (K.neg K.one)) _ = _
      generalize D K 3 n (minor (idM K) (t + 1)) (minor (neg K M) (t + 1)) K.zero = q
      generalize trace (toSemi K) n (sh M) = T
      generalize sum (toSemi K) (fun r => K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)) (rng n) = S
      generalize M 0 (t + 1) = b; generalize M (t + 1) 0 = c
      generalize sg K t = s at hs ⊢
      have e : K.mul (K.mul s (K.neg K.one)) (K.add (K.mul (K.neg b) (K.mul s (K.add (K.mul (K.neg c) (K.neg T)) (K.neg S)))) (K.mul K.zero q))
          = K.mul (K.mul s s) (K.mul b (K.add (K.mul c T) (K.neg S))) := by lib_ring
      rw [e, hs]; lib_ring
    rw [es, e0a, e0b]
    show K.add (K.mul K.one (K.add (K.mul (K.neg (M 0 0)) (e2 K n (sh M))) (K.mul K.one (K.neg (e3 K n (sh M)))))) _
      = K.neg (K.add (K.add (e3 K n (sh M)) (K.mul (M 0 0) (e2 K n (sh M)))) (K.neg _))
    generalize e3 K n (sh M) = E3; generalize e2 K n (sh M) = E2; generalize M 0 0 = m
    generalize sum (toSemi K) (fun t => K.mul (M 0 (t + 1))
          (K.add (K.mul (M (t + 1) 0) (trace (toSemi K) n (sh M)))
            (K.neg (sum (toSemi K) (fun r => K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)) (rng n))))) (rng n) = Y
    lib_ring

/-- **c₃(M) = e3(M)** (coefficient of CharPolyC). -/
theorem c3_e3 (n : Nat) (M : Nat → Nat → R) : LibCharPolyC.c K 3 n M = e3 K n M := by
  show K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (D K 3 n (idM K) (neg K M) K.zero) = _
  rw [D3_e3]; generalize e3 K n M = e; lib_ring

end LibE3Rec

#print axioms LibE3Rec.D2_Z
#print axioms LibE3Rec.D3_e3
#print axioms LibE3Rec.c3_e3

#print axioms LibE3Rec.skip_cr
