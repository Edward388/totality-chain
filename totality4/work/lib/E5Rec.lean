/-
  lib/E5Rec.lean — T46 shared library, cycle 651 (G445c): the x⁵ coefficient of the local factor (any n).

  Any commutative ring, q4 t r s u = d4(B_{t+1}, B_{r+1}, B_{s+1}, B_{u+1}; columns 0, r+1, s+1, u+1):
    D4_Z    D₄(Z_t, minor B (t+1), 0) = (−1)^t Σ_{r<s<u} q4 t r s u
    e5      e5 (n+1) M = e5(sh M) + M₀₀ e4(sh M) − Σ_t M₀,ₜ₊₁ Q4_t
    D5_e5   D₅(I, −M, 0) = −e5 M,   c5_e5   c₅ = e5 (any n)
  Lean 4 core only, no axioms.
-/
import lib.ZPerm4

namespace LibE5Rec
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetPoly LibDetDep LibCharLin LibCharCoef LibTwoRow LibTwoRowDet LibPermRows LibZPerm LibPermRows4 LibD3Rows LibZPerm4 LibE4Rec

variable {R : Type} (K : CRing R)

def q4 (B : Nat → Nat → R) (t r s u : Nat) : R :=
  d4 K (fun c => B (t + 1) c) (fun c => B (r + 1) c) (fun c => B (s + 1) c) (fun c => B (u + 1) c) 0 (r + 1) (s + 1) (u + 1)

def Q4 (M : Nat → Nat → R) (n t : Nat) : R :=
  sum (toSemi K) (fun r => sum (toSemi K) (fun s => sum (toSemi K) (fun u => K.mul (I K r s) (K.mul (I K s u) (q4 K M t r s u))) (rng n)) (rng n)) (rng n)

theorem mB_entry (B : Nat → Nat → R) (t x y : Nat) (h : y ≠ t) : minor B (t + 1) x (cr t y) = B (x + 1) (y + 1) := by
  show B (x + 1) (cond (Nat.blt (cr t y) (t + 1)) (cr t y) (cr t y + 1)) = _; rw [LibE3Rec.skip_cr t y h]
theorem mB0 (B : Nat → Nat → R) (t x : Nat) : minor B (t + 1) x 0 = B (x + 1) 0 := rfl

theorem I_lt (r s : Nat) (h : r < s) : I K r s = K.one := by unfold I; rw [decide_eq_true h]; rfl
theorem I_ge (r s : Nat) (h : s ≤ r) : I K r s = K.zero := by unfold I; rw [decide_eq_false (Nat.not_lt_of_le h)]; rfl

theorem pt4 (n t : Nat) (ht : t < n) (B : Nat → Nat → R) (r s u : Nat) (hr : r < n) (hs : s < n) (hu : u < n) :
    K.mul (I K r s) (K.mul (I K s u) (det K n (S3 (setRow (Z K t) t (minor B (t + 1) t)) r s u
      (setRow (minor B (t + 1)) t (LibDZeroRow.zr K) r) (setRow (minor B (t + 1)) t (LibDZeroRow.zr K) s) (setRow (minor B (t + 1)) t (LibDZeroRow.zr K) u))))
      = K.mul (sg K t) (K.mul (I K r s) (K.mul (I K s u) (q4 K B t r s u))) := by
  cases Nat.lt_or_ge r s with
  | inr h => rw [I_ge K r s h]; generalize I K s u = a; generalize det K n _ = d; generalize q4 K B t r s u = q; generalize sg K t = g; lib_ring
  | inl hrs =>
    cases Nat.lt_or_ge s u with
    | inr h => rw [I_ge K s u h]; generalize I K r s = a; generalize det K n _ = d; generalize q4 K B t r s u = q; generalize sg K t = g; lib_ring
    | inl hsu =>
      have hru : r < u := Nat.lt_trans hrs hsu
      rw [I_lt K r s hrs, I_lt K s u hsu]
      have ers : r ≠ s := Nat.ne_of_lt hrs; have esu : s ≠ u := Nat.ne_of_lt hsu; have eru : r ≠ u := Nat.ne_of_lt hru
      cases Nat.decEq t r with
      | isTrue e =>
        subst e
        rw [LibDetRow.det_row_zero K n _ t hr (fun j => by
          show setRow (setRow (setRow _ t _) s _) u _ t j = K.zero
          rw [sr_o _ _ _ _ _ eru, sr_o _ _ _ _ _ ers, sr_i, sr_i]; rfl)]
        unfold q4 d4 d3; dsimp only
        generalize sg K t = g; lib_ring
      | isFalse er =>
        cases Nat.decEq t s with
        | isTrue e =>
          subst e
          rw [LibDetRow.det_row_zero K n _ t hs (fun j => by
            show setRow (setRow (setRow _ r _) t _) u _ t j = K.zero
            rw [sr_o _ _ _ _ _ esu, sr_i, sr_i]; rfl)]
          unfold q4 d4 d3; dsimp only
          generalize sg K t = g; lib_ring
        | isFalse es =>
          cases Nat.decEq t u with
          | isTrue e =>
            subst e
            rw [LibDetRow.det_row_zero K n _ t hu (fun j => by
              show setRow (setRow (setRow _ r _) s _) t _ t j = K.zero
              rw [sr_i, sr_i]; rfl)]
            unfold q4 d4 d3; dsimp only
            generalize sg K t = g; lib_ring
          | isFalse eu =>
            have hd : det K n (S3 (setRow (Z K t) t (minor B (t + 1) t)) r s u
                (setRow (minor B (t + 1)) t (LibDZeroRow.zr K) r) (setRow (minor B (t + 1)) t (LibDZeroRow.zr K) s) (setRow (minor B (t + 1)) t (LibDZeroRow.zr K) u))
                = det K n (setRow (setRow (setRow (setRow (Z K t) t (minor B (t + 1) t)) r (minor B (t + 1) r)) s (minor B (t + 1) s)) u (minor B (t + 1) u)) :=
              det_ext K n _ _ (fun a j _ _ => by
                show setRow (setRow (setRow (setRow (Z K t) t (minor B (t + 1) t)) r (setRow (minor B (t + 1)) t (LibDZeroRow.zr K) r)) s (setRow (minor B (t + 1)) t (LibDZeroRow.zr K) s)) u (setRow (minor B (t + 1)) t (LibDZeroRow.zr K) u) a j = _
                cases Nat.decEq a u with
                | isTrue e => subst e; rw [sr_i, sr_i, sr_o _ _ _ _ _ (fun h => eu h.symm)]
                | isFalse e =>
                  rw [sr_o _ _ _ _ _ e, sr_o _ _ _ _ _ e]
                  cases Nat.decEq a s with
                  | isTrue e' => subst e'; rw [sr_i, sr_i, sr_o _ _ _ _ _ (fun h => es h.symm)]
                  | isFalse e' =>
                    rw [sr_o _ _ _ _ _ e', sr_o _ _ _ _ _ e']
                    cases Nat.decEq a r with
                    | isTrue e'' => subst e''; rw [sr_i, sr_i, sr_o _ _ _ _ _ (fun h => er h.symm)]
                    | isFalse e'' => rw [sr_o _ _ _ _ _ e'', sr_o _ _ _ _ _ e''])
            rw [hd, four_row K n t r s u ht hr hs hu er es eu ers eru esu]
            have err : r ≠ t := fun h => er h.symm
            have ess : s ≠ t := fun h => es h.symm
            have euu : u ≠ t := fun h => eu h.symm
            unfold q4 d4 d3; dsimp only
            (try rw [mB_entry B t t r err])
            (try rw [mB_entry B t t s ess])
            (try rw [mB_entry B t t u euu])
            (try rw [mB0 B t t])
            (try rw [mB_entry B t r r err])
            (try rw [mB_entry B t r s ess])
            (try rw [mB_entry B t r u euu])
            (try rw [mB0 B t r])
            (try rw [mB_entry B t s r err])
            (try rw [mB_entry B t s s ess])
            (try rw [mB_entry B t s u euu])
            (try rw [mB0 B t s])
            (try rw [mB_entry B t u r err])
            (try rw [mB_entry B t u s ess])
            (try rw [mB_entry B t u u euu])
            (try rw [mB0 B t u])
            generalize sg K t = g; lib_ring

theorem D4_Z (n t : Nat) (ht : t < n) (B : Nat → Nat → R) :
    D K 4 n (Z K t) (minor B (t + 1)) K.zero = K.mul (sg K t) (Q4 K B n t) := by
  rw [LibDZeroRow.D_zero_row K n t 3 (Z K t) (minor B (t + 1)) ht (fun c => skip_ne K t c), D3_rows]
  unfold T3 Q4
  refine Eq.trans ?_ (mul_sum (toSemi K) (sg K t) _ _).symm
  apply sum_ext_mem (toSemi K); intro r hr
  refine Eq.trans ?_ (mul_sum (toSemi K) (sg K t) _ _).symm
  apply sum_ext_mem (toSemi K); intro s hs
  refine Eq.trans ?_ (mul_sum (toSemi K) (sg K t) _ _).symm
  apply sum_ext_mem (toSemi K); intro u hu
  exact pt4 K n t ht B r s u (LibBinom.mem_rng hr) (LibBinom.mem_rng hs) (LibBinom.mem_rng hu)

def e5 : Nat → (Nat → Nat → R) → R
  | 0, _ => K.zero
  | n + 1, M => K.add (K.add (e5 n (LibCharQuad.sh M)) (K.mul (M 0 0) (e4 K n (LibCharQuad.sh M))))
      (K.neg (sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (Q4 K M n t)) (rng n)))

theorem q4_neg (M : Nat → Nat → R) (t r s u : Nat) : q4 K (neg K M) t r s u = q4 K M t r s u := by
  unfold q4 d4 d3 neg; dsimp only; lib_ring

theorem Q4_neg (M : Nat → Nat → R) (n t : Nat) : Q4 K (neg K M) n t = Q4 K M n t := by
  unfold Q4
  apply sum_ext (toSemi K); intro r; apply sum_ext (toSemi K); intro s; apply sum_ext (toSemi K); intro u
  rw [q4_neg]

/-- **D₅(I, −M, 0) = −e5(M).** -/
theorem D5_e5 : ∀ (n : Nat) (M : Nat → Nat → R), D K 5 n (idM K) (neg K M) K.zero = K.neg (e5 K n M)
  | 0, _ => by show K.zero = K.neg K.zero; lib_ring
  | n + 1, M => by
    show sum (toSemi K) (fun j => K.mul (sg K j)
        (K.add (K.mul (K.neg (M 0 j)) (D K 4 n (minor (idM K) j) (minor (neg K M) j) K.zero))
          (K.mul (idM K 0 j) (D K 5 n (minor (idM K) j) (minor (neg K M) j) K.zero)))) (rng (n + 1)) = _
    rw [LibDetKernel.sum_split0]
    have e0a : D K 4 n (minor (idM K) 0) (minor (neg K M) 0) K.zero = e4 K n (LibCharQuad.sh M) :=
      (D_ext K n 4 _ (idM K) _ (neg K (LibCharQuad.sh M)) K.zero (fun r c _ _ => idM_succ K r c) (fun _ _ _ _ => rfl)).trans (D4_e4 K n _)
    have e0b : D K 5 n (minor (idM K) 0) (minor (neg K M) 0) K.zero = K.neg (e5 K n (LibCharQuad.sh M)) :=
      (D_ext K n 5 _ (idM K) _ (neg K (LibCharQuad.sh M)) K.zero (fun r c _ _ => idM_succ K r c) (fun _ _ _ _ => rfl)).trans (D5_e5 n _)
    have es : sum (toSemi K) (fun t => K.mul (sg K (t + 1))
        (K.add (K.mul (K.neg (M 0 (t + 1))) (D K 4 n (minor (idM K) (t + 1)) (minor (neg K M) (t + 1)) K.zero))
          (K.mul (idM K 0 (t + 1)) (D K 5 n (minor (idM K) (t + 1)) (minor (neg K M) (t + 1)) K.zero)))) (rng n)
        = sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (Q4 K M n t)) (rng n) := by
      apply sum_ext_mem (toSemi K); intro t ht
      have hz : D K 4 n (minor (idM K) (t + 1)) (minor (neg K M) (t + 1)) K.zero = K.mul (sg K t) (Q4 K (neg K M) n t) :=
        D4_Z K n t (LibBinom.mem_rng ht) (neg K M)
      rw [hz, Q4_neg, idM_zero_succ]
      have hs := LibCompanionChar.sg_sq K t
      show K.mul (K.mul (sg K t) (K.neg K.one)) _ = _
      generalize D K 5 n (minor (idM K) (t + 1)) (minor (neg K M) (t + 1)) K.zero = w
      generalize Q4 K M n t = Qv; generalize M 0 (t + 1) = b
      generalize sg K t = g at hs ⊢
      have e : K.mul (K.mul g (K.neg K.one)) (K.add (K.mul (K.neg b) (K.mul g Qv)) (K.mul K.zero w))
          = K.mul (K.mul g g) (K.mul b Qv) := by lib_ring
      rw [e, hs]; lib_ring
    rw [es, e0a, e0b]
    show K.add (K.mul K.one (K.add (K.mul (K.neg (M 0 0)) (e4 K n (LibCharQuad.sh M))) (K.mul K.one (K.neg (e5 K n (LibCharQuad.sh M)))))) _
      = K.neg (K.add (K.add (e5 K n (LibCharQuad.sh M)) (K.mul (M 0 0) (e4 K n (LibCharQuad.sh M))))
          (K.neg (sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (Q4 K M n t)) (rng n))))
    generalize e5 K n (LibCharQuad.sh M) = E5; generalize e4 K n (LibCharQuad.sh M) = E4; generalize M 0 0 = m
    generalize sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (Q4 K M n t)) (rng n) = Y
    lib_ring

/-- **c₅(M) = e5(M)** (any n). -/
theorem c5_e5 (n : Nat) (M : Nat → Nat → R) : LibCharPolyC.c K 5 n M = e5 K n M := by
  show K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (D K 5 n (idM K) (neg K M) K.zero) = _
  rw [D5_e5]; generalize e5 K n M = e; lib_ring

end LibE5Rec

#print axioms LibE5Rec.pt4
#print axioms LibE5Rec.D4_Z
#print axioms LibE5Rec.c5_e5

#print axioms LibE5Rec.mB_entry
#print axioms LibE5Rec.mB0
#print axioms LibE5Rec.I_lt
#print axioms LibE5Rec.I_ge
#print axioms LibE5Rec.q4_neg
#print axioms LibE5Rec.Q4_neg
#print axioms LibE5Rec.D5_e5
