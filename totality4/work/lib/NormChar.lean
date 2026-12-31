/-
  lib/NormChar.lean — T46 shared library (G1624): in R[x]/(G), G = x^(N+1) + Σ_{i≤N} g_i x^i (N ≥ 1),
  the norm of x − t is G(x) (the multiplication matrix of t is the companion matrix).

    t_top          t^(N+1) = −g  (as a coefficient vector)
    coeff_tpow     (t^(j+1))_i = [i = j+1] (j < N),  −g_i (j = N)
    MA_sub         M_{x−t} = x·I − M_t
    MA_xc          M_{x−t} agrees with LibCompanionChar.xc g N x on 0 ≤ i, j ≤ N
    norm_char      N(x − t) = x^(N+1) + Σ_{i≤N} g_i x^i
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QNorm
import lib.CompanionChar

namespace LibNormChar
open DetChain LibRing LibNewton LibCvAlg LibTPoly LibKumRing LibKumFrob LibMonicQuot LibQMono LibSum LibSemi LibMat LibDet
  LibLegSum LibQNorm

variable {R : Type} (K : CRing R) (N : Nat) (g : Nat → R) (hg : Supp K g (N + 1))

theorem t_top (hN : 1 ≤ N) : pw (qR K N g hg) (tt K N) (N + 1) = build N (fun i => K.neg (g i)) := by
  have hs : Supp K (fun i => K.neg (g i)) (N + 1) := fun i hi => by show K.neg (g i) = K.zero; rw [hg i hi]; lib_ring
  show (qR K N g hg).mul (pw (qR K N g hg) (tt K N) N) (mono K N 1 K.one) = _
  rw [tpowQ K N g hg hN N (Nat.le_refl N)]
  refine mul_char K N g hg _ _ hs ⟨dl K K.one, 1, fun i hi => match i, hi with
    | 0, hi => absurd hi (Nat.not_succ_le_zero 0)
    | _ + 1, _ => rfl, fun i => ?_⟩
  show cv K (coeff K N (mono K N N K.one)) (coeff K N (mono K N 1 K.one)) i
    = K.add (K.neg (g i)) (K.add (cv K g (dl K K.one) i) (shN K (N + 1) (dl K K.one) i))
  rw [cv_ext K i _ (shN K N (dl K K.one)) _ (shN K 1 (dl K K.one)) (coeff_mono K K.one (Nat.le_refl N)) (coeff_mono K K.one hN),
    cvM, cv_dl_r, show K.mul K.one K.one = K.one by lib_ring]
  generalize shN K (N + 1) (dl K K.one) i = X; generalize g i = a; lib_ring

theorem coeff_tpow_lt (hN : 1 ≤ N) (j i : Nat) (hj : j < N) :
    coeff K N (pw (qR K N g hg) (tt K N) (j + 1)) i = idM K i (j + 1) := by
  rw [tpowQ K N g hg hN (j + 1) hj, coeff_mono K K.one hj, shN_dl_ind]

theorem coeff_tpow_top (hN : 1 ≤ N) (i : Nat) (hi : i ≤ N) :
    coeff K N (pw (qR K N g hg) (tt K N) (N + 1)) i = K.neg (g i) := by
  rw [t_top K N g hg hN, coeff_build K N _ i hi]

theorem coeff_qneg (Y : TP R N) (i : Nat) (hi : i ≤ N) : coeff K N ((qR K N g hg).neg Y) i = K.neg (coeff K N Y i) :=
  coeff_build K N _ i hi

theorem MA_sub (hN : 1 ≤ N) (x : R) (i j : Nat) (hi : i ≤ N) (hj : j ≤ N) :
    MA K N g hg ((qR K N g hg).add (mono K N 0 x) ((qR K N g hg).neg (tt K N))) i j
      = K.add (K.mul x (idM K i j)) (K.neg (coeff K N (pw (qR K N g hg) (tt K N) (j + 1)) i)) := by
  show coeff K N ((qR K N g hg).mul ((qR K N g hg).add (mono K N 0 x) ((qR K N g hg).neg (tt K N))) (pw (qR K N g hg) (tt K N) j)) i = _
  rw [show (qR K N g hg).mul ((qR K N g hg).add (mono K N 0 x) ((qR K N g hg).neg (tt K N))) (pw (qR K N g hg) (tt K N) j)
      = (qR K N g hg).add ((qR K N g hg).mul (mono K N 0 x) (pw (qR K N g hg) (tt K N) j))
          ((qR K N g hg).neg ((qR K N g hg).mul (pw (qR K N g hg) (tt K N) j) (tt K N))) by
        generalize mono K N 0 x = a; generalize pw (qR K N g hg) (tt K N) j = b; generalize tt K N = c; lib_ring,
    coeff_qadd K N g hg _ _ i hi, coeff_qneg K N g hg _ i hi]
  show K.add (coeff K N ((qR K N g hg).mul (mono K N 0 x) (pw (qR K N g hg) (tt K N) j)) i)
      (K.neg (coeff K N (pw (qR K N g hg) (tt K N) (j + 1)) i)) = _
  rw [coeff_cmul, tpowQ K N g hg hN j hj, coeff_mono K K.one hj, shN_dl_ind]

theorem beq_self : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

theorem beq_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem idM_ne {i j : Nat} (h : i ≠ j) : idM K i j = K.zero := by
  show indK (toSemi K) (decide (i = j)) = K.zero
  rw [decide_eq_false h]; rfl

theorem idM_eq (i : Nat) : idM K i i = K.one := by
  show indK (toSemi K) (decide (i = i)) = K.one
  rw [decide_eq_true rfl]; rfl

theorem MA_xc (hN : 1 ≤ N) (x : R) (i j : Nat) (hi : i ≤ N) (hj : j ≤ N) :
    MA K N g hg ((qR K N g hg).add (mono K N 0 x) ((qR K N g hg).neg (tt K N))) i j = LibCompanionChar.xc K g N x i j := by
  rw [MA_sub K N g hg hN x i j hi hj]
  show _ = K.add (K.add (cond (Nat.beq j N) (g i) K.zero) (cond (Nat.beq i j) x K.zero)) (K.neg (cond (Nat.beq i (j + 1)) K.one K.zero))
  have hb : ∀ a b : Nat, cond (Nat.beq a b) K.one K.zero = idM K a b := fun a b => by
    cases Nat.decEq a b with
    | isTrue h => rw [h, beq_self, idM_eq]; rfl
    | isFalse h => rw [beq_ne h, idM_ne K h]; rfl
  have hx : ∀ a b : Nat, cond (Nat.beq a b) x K.zero = K.mul x (idM K a b) := fun a b => by
    cases Nat.decEq a b with
    | isTrue h => rw [h, beq_self, idM_eq]; show x = K.mul x K.one; lib_ring
    | isFalse h => rw [beq_ne h, idM_ne K h]; show K.zero = K.mul x K.zero; lib_ring
  rw [hx]
  cases Nat.lt_or_ge j N with
  | inl hlt =>
    rw [coeff_tpow_lt K N g hg hN j i hlt, beq_ne (Nat.ne_of_lt hlt), hb]
    show _ = K.add (K.add K.zero _) _; generalize K.mul x (idM K i j) = a; generalize idM K i (j + 1) = b; lib_ring
  | inr hge =>
    have hjN : j = N := Nat.le_antisymm hj hge
    rw [hjN, coeff_tpow_top K N g hg hN i hi, beq_self,
      beq_ne (show i ≠ N + 1 from fun e => Nat.not_succ_le_self N (by rw [e] at hi; exact hi))]
    show _ = K.add (K.add (g i) _) (K.neg K.zero); generalize K.mul x (idM K i N) = a; generalize g i = b; lib_ring

/-- **N(x − t) = G(x).** -/
theorem norm_char (hN : 1 ≤ N) (x : R) :
    normQ K N g hg ((qR K N g hg).add (mono K N 0 x) ((qR K N g hg).neg (tt K N)))
      = K.add (pw K x (N + 1)) (sum (toSemi K) (fun i => K.mul (g i) (pw K x i)) (rng (N + 1))) := by
  unfold normQ
  rw [det_ext K (N + 1) _ (LibCompanionChar.xc K g N x)
    (fun i j hi hj => MA_xc K N g hg hN x i j (Nat.le_of_lt_succ hi) (Nat.le_of_lt_succ hj))]
  exact LibCompanionChar.char_comp K N g x

end LibNormChar

#print axioms LibNormChar.t_top
#print axioms LibNormChar.MA_xc
#print axioms LibNormChar.norm_char

#print axioms LibNormChar.coeff_tpow_lt
#print axioms LibNormChar.coeff_tpow_top
#print axioms LibNormChar.coeff_qneg
#print axioms LibNormChar.MA_sub
#print axioms LibNormChar.beq_self
#print axioms LibNormChar.beq_ne
#print axioms LibNormChar.idM_ne
#print axioms LibNormChar.idM_eq
