/-
  lib/ASFixed.lean — T46 shared library (G1597a): Frobenius-fixed elements of the Artin–Schreier ring are constants.
  Setting of LibASFrob: E = R[x]/(x^p − x − c), char p, a^Q = a on R (Q = p^e), T = trc c e,
  k·T a unit of R for 1 ≤ k ≤ p − 1.

    xj j           t + j·T
    sig_x          (t + jT)^Q = t + (j+1)T
    ev_xj          B^Q = B ⇒ B(t + jT) = B for all j
    distU_xs       the roots t, t + T, …, t + (p−1)T have unit differences
    fixed_scalar   B^Q = B ⇒ B = b₀ (a constant)       (LibRootsUnit on B(X) − B, degree < p, p roots)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASFrob
import lib.RootsUnit

namespace LibASFixed
open DetChain LibRing LibNewton LibCvAlg LibTPoly LibKumRing LibKumFrob LibMonicQuot LibASRing LibQMono LibASFrob
  LibPoly LibRootsUnit

variable {R : Type} (K : CRing R) (p1 : Nat) (hp : LibZp.Prime1 p1) (hc : castN K (p1 + 1) = K.zero)
  (c : R) (hN : 1 ≤ p1) (e : Nat) (hF : ∀ a : R, pw K a ((p1 + 1) ^ e) = a)

/-- t + j·T -/
def xj (j : Nat) : TP R p1 := (asR K p1 c hN).add (tt K p1) (mono K p1 0 (K.mul (castN K j) (trc K p1 c e)))

theorem mono0_addA (a b : R) : (asR K p1 c hN).add (mono K p1 0 a) (mono K p1 0 b) = mono K p1 0 (K.add a b) :=
  mono0_add K p1 (asg K c) (asg_supp K p1 c hN) a b

theorem mono0_mulA (a b : R) : (asR K p1 c hN).mul (mono K p1 0 a) (mono K p1 0 b) = mono K p1 0 (K.mul a b) :=
  mono0_mul K p1 (asg K c) (asg_supp K p1 c hN) a b

include hp hc hF in
theorem sig_x (j : Nat) : pw (asR K p1 c hN) (xj K p1 c hN e j) ((p1 + 1) ^ e) = xj K p1 c hN e (j + 1) := by
  have fa := frob_charQ K p1 (asg K c) (asg_supp K p1 c hN) p1 hp hc e (tt K p1) (mono K p1 0 (K.mul (castN K j) (trc K p1 c e)))
  have em := emb_pwQ K p1 (asg K c) (asg_supp K p1 c hN) (K.mul (castN K j) (trc K p1 c e)) ((p1 + 1) ^ e)
  have tq := t_Qe K p1 hp hc c hN e
  show pw (asR K p1 c hN) ((asR K p1 c hN).add (tt K p1) (mono K p1 0 (K.mul (castN K j) (trc K p1 c e)))) ((p1 + 1) ^ e)
    = (asR K p1 c hN).add (tt K p1) (mono K p1 0 (K.mul (K.add K.one (castN K j)) (trc K p1 c e)))
  have e1 : pw (asR K p1 c hN) ((asR K p1 c hN).add (tt K p1) (mono K p1 0 (K.mul (castN K j) (trc K p1 c e)))) ((p1 + 1) ^ e)
      = (asR K p1 c hN).add ((asR K p1 c hN).add (tt K p1) (mono K p1 0 (trc K p1 c e))) (mono K p1 0 (K.mul (castN K j) (trc K p1 c e))) := by
    refine fa.trans ?_
    exact congr (congrArg (asR K p1 c hN).add tq) (em.trans (by rw [hF]))
  rw [e1, show mono K p1 0 (K.mul (K.add K.one (castN K j)) (trc K p1 c e))
      = mono K p1 0 (K.add (trc K p1 c e) (K.mul (castN K j) (trc K p1 c e))) from
        mono_congr K p1 0 (by generalize castN K j = a; generalize trc K p1 c e = b; lib_ring),
    ← mono0_addA K p1 c hN]
  generalize mono K p1 0 (trc K p1 c e) = u; generalize mono K p1 0 (K.mul (castN K j) (trc K p1 c e)) = v
  generalize tt K p1 = w; lib_ring

theorem xj_zero : xj K p1 c hN e 0 = tt K p1 := by
  show (asR K p1 c hN).add (tt K p1) (mono K p1 0 (K.mul K.zero (trc K p1 c e))) = tt K p1
  rw [mono_congr K p1 0 (show K.mul K.zero (trc K p1 c e) = K.zero by generalize trc K p1 c e = b; lib_ring),
    mono0_zeroQ K p1 (asg K c) (asg_supp K p1 c hN)]
  show (qR K p1 (asg K c) (asg_supp K p1 c hN)).add (tt K p1) (qR K p1 (asg K c) (asg_supp K p1 c hN)).zero = tt K p1
  generalize tt K p1 = w; lib_ring

/-- the constant-coefficient list of B -/
def cl (B : TP R p1) : List (TP R p1) := clL K p1 (coeff K p1 B) 0 (p1 + 1)

include hp hc hF in
theorem ev_xj (B : TP R p1) (hB : pw (asR K p1 c hN) B ((p1 + 1) ^ e) = B) :
    ∀ j, ev (asR K p1 c hN) (cl K p1 B) (xj K p1 c hN e j) = B
  | 0 => by rw [xj_zero]; exact decompQ K p1 (asg K c) (asg_supp K p1 c hN) hN B
  | j + 1 => by
    rw [← sig_x K p1 hp hc c hN e hF j]
    refine (ev_frob K p1 hp hc c hN e hF (coeff K p1 B) (xj K p1 c hN e j) 0 (p1 + 1)).symm.trans ?_
    show pw (asR K p1 c hN) (ev (asR K p1 c hN) (cl K p1 B) (xj K p1 c hN e j)) ((p1 + 1) ^ e) = B
    rw [ev_xj B hB j, hB]

/-- the roots t + iT, …, t + (i+n−1)T -/
def xs : Nat → Nat → List (TP R p1)
  | _, 0 => []
  | i, n + 1 => xj K p1 c hN e i :: xs (i + 1) n

theorem len_xs : ∀ i n, (xs K p1 c hN e i n).length = n
  | _, 0 => rfl
  | i, n + 1 => congrArg (· + 1) (len_xs (i + 1) n)

theorem len_clL (f : Nat → R) : ∀ i n, (clL K p1 f i n).length = n
  | _, 0 => rfl
  | i, n + 1 => congrArg (· + 1) (len_clL f (i + 1) n)

theorem mem_xs : ∀ (i n : Nat) (b : TP R p1), b ∈ xs K p1 c hN e i n → ∃ d, d < n ∧ b = xj K p1 c hN e (i + d)
  | _, 0, _, hb => nomatch hb
  | i, n + 1, b, hb => by
    cases hb with
    | head => exact ⟨0, Nat.zero_lt_succ n, rfl⟩
    | tail _ h =>
      obtain ⟨d, hd, hb⟩ := mem_xs (i + 1) n b h
      exact ⟨d + 1, Nat.succ_lt_succ hd, by rw [hb, show i + 1 + d = i + (d + 1) by lib_nat]⟩

theorem xj_shift (i d : Nat) :
    xj K p1 c hN e (i + d) = (asR K p1 c hN).add (xj K p1 c hN e i) (mono K p1 0 (K.mul (castN K d) (trc K p1 c e))) := by
  show (asR K p1 c hN).add (tt K p1) (mono K p1 0 (K.mul (castN K (i + d)) (trc K p1 c e)))
    = (asR K p1 c hN).add ((asR K p1 c hN).add (tt K p1) (mono K p1 0 (K.mul (castN K i) (trc K p1 c e)))) (mono K p1 0 (K.mul (castN K d) (trc K p1 c e)))
  rw [LibBinom.castN_add K i d,
    mono_congr K p1 0 (show K.mul (K.add (castN K i) (castN K d)) (trc K p1 c e)
      = K.add (K.mul (castN K i) (trc K p1 c e)) (K.mul (castN K d) (trc K p1 c e)) by
        generalize castN K i = a; generalize castN K d = b; generalize trc K p1 c e = t; lib_ring),
    ← mono0_addA K p1 c hN]
  generalize mono K p1 0 (K.mul (castN K i) (trc K p1 c e)) = u; generalize mono K p1 0 (K.mul (castN K d) (trc K p1 c e)) = v
  generalize tt K p1 = w; lib_ring

theorem distU_xs (hU : ∀ k, 1 ≤ k → k ≤ p1 → ∃ w, K.mul (K.mul (castN K k) (trc K p1 c e)) w = K.one) :
    ∀ i n, i + n ≤ p1 + 1 → DistU (asR K p1 c hN) (xs K p1 c hN e i n)
  | _, 0, _ => trivial
  | i, n + 1, h => by
    refine ⟨fun b hb => ?_, distU_xs hU (i + 1) n (by rw [show i + 1 + n = i + (n + 1) by lib_nat]; exact h)⟩
    obtain ⟨d, hd, hb⟩ := mem_xs K p1 c hN e (i + 1) n b hb
    have hk : d + 1 ≤ p1 := Nat.le_of_succ_le_succ (Nat.le_trans
      (show d + 1 + 1 ≤ i + (n + 1) by
        rw [show i + (n + 1) = (n + 1) + i by lib_nat]
        exact Nat.le_trans (Nat.succ_le_succ hd) (Nat.le_add_right _ _)) h)
    obtain ⟨w, hw⟩ := hU (d + 1) (Nat.succ_le_succ (Nat.zero_le d)) hk
    refine ⟨mono K p1 0 w, ?_⟩
    rw [hb, show i + 1 + d = i + (d + 1) by lib_nat, xj_shift]
    have e2 : sub (asR K p1 c hN) ((asR K p1 c hN).add (xj K p1 c hN e i) (mono K p1 0 (K.mul (castN K (d + 1)) (trc K p1 c e)))) (xj K p1 c hN e i)
        = mono K p1 0 (K.mul (castN K (d + 1)) (trc K p1 c e)) := by
      generalize xj K p1 c hN e i = a; generalize mono K p1 0 (K.mul (castN K (d + 1)) (trc K p1 c e)) = m; lib_ring
    rw [e2, mono0_mulA, hw]; rfl

theorem allZ_clL (f : Nat → R) : ∀ i n, AllZ (asR K p1 c hN) (clL K p1 f i n) → ∀ d, d < n → f (i + d) = K.zero
  | _, 0, _, _, hd => absurd hd (Nat.not_lt_zero _)
  | i, n + 1, h, 0, _ => by
    have h0 : mono K p1 0 (f i) = (asR K p1 c hN).zero := h.1
    have := congrArg (fun A => coeff K p1 A 0) h0
    rw [coeff_mono K _ (Nat.zero_le p1) 0,
      show coeff K p1 (asR K p1 c hN).zero 0 = K.zero from coeff_build K p1 _ 0 (Nat.zero_le p1)] at this
    exact this
  | i, n + 1, h, d + 1, hd => by
    rw [show i + (d + 1) = (i + 1) + d by lib_nat]
    exact allZ_clL f (i + 1) n h.2 d (Nat.lt_of_succ_lt_succ hd)

include hp hc hF in
/-- **Frobenius-fixed elements are constants.** -/
theorem fixed_scalar (hU : ∀ k, 1 ≤ k → k ≤ p1 → ∃ w, K.mul (K.mul (castN K k) (trc K p1 c e)) w = K.one)
    (B : TP R p1) (hB : pw (asR K p1 c hN) B ((p1 + 1) ^ e) = B) : B = mono K p1 0 (coeff K p1 B 0) := by
  let E := asR K p1 c hN
  let H : List (TP R p1) := sub E (mono K p1 0 (coeff K p1 B 0)) B :: clL K p1 (coeff K p1 B) 1 p1
  have hev : ∀ x, ev E H x = sub E (ev E (cl K p1 B) x) B := fun x => by
    show E.add (sub E (mono K p1 0 (coeff K p1 B 0)) B) (E.mul x (ev E (clL K p1 (coeff K p1 B) 1 p1) x))
      = sub E (E.add (mono K p1 0 (coeff K p1 B 0)) (E.mul x (ev E (clL K p1 (coeff K p1 B) 1 p1) x))) B
    generalize mono K p1 0 (coeff K p1 B 0) = a; generalize ev E (clL K p1 (coeff K p1 B) 1 p1) x = q; lib_ring
  have hz : AllZ E H := allZ_of_rootsU E (xs K p1 c hN e 0 (p1 + 1)) H
    (distU_xs K p1 c hN e hU 0 (p1 + 1) (Nat.le_of_eq (Nat.zero_add _)))
    (by rw [len_xs]; show (clL K p1 (coeff K p1 B) 1 p1).length + 1 ≤ p1 + 1; rw [len_clL]; exact Nat.le_refl _)
    (fun x hx => by
      obtain ⟨d, _, hxd⟩ := mem_xs K p1 c hN e 0 (p1 + 1) x hx
      rw [hev, hxd, ev_xj K p1 hp hc c hN e hF B hB]
      generalize B = b; lib_ring)
  have hk := allZ_clL K p1 c hN (coeff K p1 B) 1 p1 hz.2
  refine tp_ext K p1 _ _ (fun k hk' => ?_)
  rw [coeff_mono K _ (Nat.zero_le p1) k]
  cases k with
  | zero => rfl
  | succ k =>
    show coeff K p1 B (k + 1) = K.zero
    rw [show k + 1 = 1 + k by lib_nat]; exact hk k (Nat.lt_of_succ_le hk')

end LibASFixed

#print axioms LibASFixed.sig_x
#print axioms LibASFixed.ev_xj
#print axioms LibASFixed.distU_xs
#print axioms LibASFixed.fixed_scalar

#print axioms LibASFixed.mono0_addA
#print axioms LibASFixed.mono0_mulA
#print axioms LibASFixed.xj_zero
#print axioms LibASFixed.len_xs
#print axioms LibASFixed.len_clL
#print axioms LibASFixed.mem_xs
#print axioms LibASFixed.xj_shift
#print axioms LibASFixed.allZ_clL
