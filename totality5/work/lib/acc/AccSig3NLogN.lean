/-
  lib/acc/AccSig3NLogN.lean — T46 shared library, P vs NP cell 5' (round 708). **n log n wires for depth-2 MOD_6
  circuits deciding Sigma_3-SAT.** Function-form gates (weights a i j, j < N = |tB|) on the b2 template tB: the input
  position of bit p is findP p tB (findP_spec); the weighted sum on fill x tB is a constant plus the weighted sum on
  x with weights a i (findP p tB) (sw_proj); wires do not grow (cX_inj). With dep2_b2 (round 664): a circuit
  T (md 6 (sum_i h_i (md 6 (sum_j a_ij y_j)))) deciding Sig3Lang at length N has
  2 n J <= 8 * 28 * W + n whenever 8 * 28 * 2^J <= n (sig3_nlogn), W the total number of wires.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCntInj
import lib.acc.AccSig3Top6
import lib.acc.AccDep2B2
namespace LibAccSig3NLogN
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw sw_congr)
open LibAccDep2Sep (gsum gsum_congr gval)
open LibAccHashSum (gsum_swap gsum_pt)
open LibAccHashAvg (cX gsum_le)
open LibAccDep2Wire (Ns)
open LibAccBinCnf (fill fillB)
open LibAccSig3Bin (Sig3Lang encSig3)
open LibAccB2Forms (bit1)
open LibAccTop6G (getB)
open LibAccProjG3 (getT getB_fill Inj)
open LibAccB2Proj (encB_fill wfB lang_iff)
open LibAccB2Inj (invr inj_tB invr_tB rng_lt mem_invr)
open LibAccSig3Mod3 (tB len_fill)
open LibAccCntInj (cX_inj)

def findP (p : Nat) : List (Bool ⊕ Nat) → Nat
  | [] => 0
  | .inl _ :: t => findP p t + 1
  | .inr q :: t => cond (Nat.beq q p) 0 (findP p t + 1)

theorem findP_spec (p : Nat) : ∀ (t : List (Bool ⊕ Nat)) (j : Nat), getT t j = .inr p →
    getT t (findP p t) = .inr p ∧ findP p t < t.length
  | [], _, h => nomatch h
  | .inl b :: t, 0, h => nomatch h
  | .inl b :: t, j + 1, h => by
    obtain ⟨h1, h2⟩ := findP_spec p t j h
    exact ⟨h1, Nat.succ_lt_succ h2⟩
  | .inr q :: t, j, h => by
    cases hb : Nat.beq q p with
    | true =>
      have e : q = p := LibMod.beq_true hb
      show getT (.inr q :: t) (cond (Nat.beq q p) 0 (findP p t + 1)) = .inr p ∧ cond (Nat.beq q p) 0 (findP p t + 1) < t.length + 1
      rw [hb]; exact ⟨by rw [e]; rfl, Nat.succ_pos _⟩
    | false =>
      show getT (.inr q :: t) (cond (Nat.beq q p) 0 (findP p t + 1)) = .inr p ∧ cond (Nat.beq q p) 0 (findP p t + 1) < t.length + 1
      rw [hb]
      match j, h with
      | 0, h0 =>
        have : q = p := Sum.inr.inj h0
        rw [this, LibMod.beq_self] at hb; exact Bool.noConfusion hb
      | j + 1, h1 =>
        obtain ⟨a1, a2⟩ := findP_spec p t j h1
        exact ⟨a1, Nat.succ_lt_succ a2⟩

theorem getT_of_mem (p : Nat) : ∀ t : List (Bool ⊕ Nat), p ∈ invr t → ∃ j, getT t j = .inr p
  | [], h => nomatch h
  | a :: t, h => by
    have h' : p ∈ LibAccProjG3.pv a ++ invr t := h
    rcases LibAccProjG3.mem_app_or _ _ _ h' with h1 | h2
    · cases a with
      | inl _ => exact nomatch h1
      | inr q =>
        have e : p = q := by cases h1 with
          | head => rfl
          | tail _ h3 => exact nomatch h3
        exact ⟨0, by rw [e]; rfl⟩
    · obtain ⟨j, hj⟩ := getT_of_mem p t h2
      exact ⟨j + 1, hj⟩

theorem mem_rng : ∀ n p, p < n → p ∈ LibAccNechCount.rng n
  | 0, p, h => absurd h (Nat.not_lt_zero p)
  | n + 1, p, h => by
    cases Nat.lt_or_ge p n with
    | inl hl => exact List.Mem.tail _ (mem_rng n p hl)
    | inr hg =>
      have e : p = n := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [e]; exact List.Mem.head _

/-- Every input bit p < n has a position in tB. -/
theorem pos_tB (W n p : Nat) (hp : p < n) : getT (tB W n) (findP p (tB W n)) = .inr p ∧ findP p (tB W n) < (tB W n).length := by
  have hm : p ∈ invr (tB W n) := by
    show p ∈ invr (LibAccBinCnf.cst (LibAccSig3Bin.hdr W) ++ LibAccBinCnf.tCnfB W (LibAccB2Proj.tmplB n))
    rw [invr_tB]; exact mem_rng n p hp
  obtain ⟨j, hj⟩ := getT_of_mem p _ hm
  exact findP_spec p _ j hj

theorem tB_lt (W n j p : Nat) (h : getT (tB W n) j = .inr p) : p < n := by
  have hm := mem_invr p (tB W n) j h
  have e : invr (tB W n) = LibAccNechCount.rng n := invr_tB W n
  rw [e] at hm; exact rng_lt n p hm

def cb : Bool ⊕ Nat → Bool
  | .inl b => b
  | .inr _ => false

theorem sw_gsum (a : Nat → Nat) (x : Nat → Bool) : ∀ n, sw a x n = gsum (fun j => cond (x j) (a j) 0) n
  | 0 => rfl
  | n + 1 => by
    show sw a x n + cond (x n) (a n) 0 = gsum (fun j => cond (x j) (a j) 0) n + cond (x n) (a n) 0
    rw [sw_gsum a x n]

theorem gsum_add (f g : Nat → Nat) : ∀ N, gsum (fun i => f i + g i) N = gsum f N + gsum g N
  | 0 => rfl
  | N + 1 => by
    show gsum (fun i => f i + g i) N + (f N + g N) = gsum f N + f N + (gsum g N + g N)
    rw [gsum_add f g N]
    generalize gsum f N = A; generalize gsum g N = B; generalize f N = C; generalize g N = D; lib_nat

theorem gsum_zero' (f : Nat → Nat) : ∀ N, (∀ i, i < N → f i = 0) → gsum f N = 0
  | 0, _ => rfl
  | N + 1, h => by
    show gsum f N + f N = 0
    rw [gsum_zero' f N (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self N))), h N (Nat.lt_succ_self N)]

theorem beq_false_of_ne (a b : Nat) (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact absurd (LibMod.beq_true hb) h

/-- Pointwise split of one template position. -/
theorem split_pt (W n : Nat) (a : Nat → Nat) (x : Nat → Bool) (j : Nat) :
    cond (fillB x (getT (tB W n) j)) (a j) 0
      = cond (cb (getT (tB W n) j)) (a j) 0
        + gsum (fun p => cond (Nat.beq (findP p (tB W n)) j) (cond (x p) (a j) 0) 0) n := by
  cases e : getT (tB W n) j with
  | inl b =>
    rw [gsum_zero' _ n (fun p hp => by
      have hs := (pos_tB W n p hp).1
      have hne : findP p (tB W n) ≠ j := fun ej => by rw [ej, e] at hs; cases hs
      rw [beq_false_of_ne _ _ hne]; rfl)]
    rfl
  | inr p0 =>
    have hp0 : p0 < n := tB_lt W n j p0 e
    have hc : ∀ p, p < n → Nat.beq (findP p (tB W n)) j = Nat.beq p0 p := by
      intro p hp
      have hs := (pos_tB W n p hp).1
      cases hb : Nat.beq p0 p with
      | true =>
        have ep : p0 = p := LibMod.beq_true hb
        rw [← ep] at hs
        have ej : findP p0 (tB W n) = j := inj_tB W n _ _ p0 hs e
        rw [← ep, ej, LibMod.beq_self]
      | false =>
        apply beq_false_of_ne
        intro ej
        rw [ej, e] at hs
        have : p0 = p := Sum.inr.inj hs
        rw [this, LibMod.beq_self] at hb; exact Bool.noConfusion hb
    rw [gsum_congr _ (fun p => cond (Nat.beq p0 p) ((fun q => cond (x q) (a j) 0) p) 0) n
      (fun p hp => by rw [hc p hp]), gsum_pt (fun q => cond (x q) (a j) 0) p0 n hp0]
    show cond (x p0) (a j) 0 = 0 + cond (x p0) (a j) 0
    rw [Nat.zero_add]

/-- Projected weights. -/
def aP (W n : Nat) (a : Nat → Nat) : Nat → Nat := fun p => a (findP p (tB W n))

/-- **Weighted sums under the template: constant + projected sum.** -/
theorem sw_proj (W n : Nat) (a : Nat → Nat) (x : Nat → Bool) :
    sw a (fun j => fillB x (getT (tB W n) j)) (tB W n).length
      = sw a (fun j => cb (getT (tB W n) j)) (tB W n).length + sw (aP W n a) x n := by
  rw [sw_gsum, sw_gsum, sw_gsum, gsum_congr _ _ _ (fun j _ => split_pt W n a x j), gsum_add, gsum_swap]
  congr 1
  apply gsum_congr
  intro p hp
  exact gsum_pt (fun j => cond (x p) (a j) 0) _ _ (pos_tB W n p hp).2

def hP (W n : Nat) (a h : Nat → Nat → Nat) : Nat → Nat → Nat :=
  fun i v => h i (md 6 (sw (a i) (fun j => cb (getT (tB W n) j)) (tB W n).length + v))

theorem gval_proj (W n : Nat) (a h : Nat → Nat → Nat) (x : Nat → Bool) (i : Nat) :
    gval (tB W n).length a h (getB (fill x (tB W n))) i = gval n (fun i => aP W n (a i)) (hP W n a h) x i := by
  show h i (md 6 (sw (a i) (getB (fill x (tB W n))) (tB W n).length))
    = h i (md 6 (sw (a i) (fun j => cb (getT (tB W n) j)) (tB W n).length + md 6 (sw (aP W n (a i)) x n)))
  rw [LibMod.md_add_r (Nat.succ_pos 5), ← sw_proj,
    sw_congr (a i) _ (fun j => fillB x (getT (tB W n) j)) _ (fun j _ => getB_fill x (tB W n) j)]

theorem cX_sw : ∀ (x : Nat → Bool) (n : Nat), LibAccB2Cnf.cX x n = sw (fun _ => 1) x n
  | _, 0 => rfl
  | x, n + 1 => by
    show LibAccB2Cnf.cX x n + cond (x n) 1 0 = sw (fun _ => 1) x n + cond (x n) 1 0
    rw [cX_sw x n]

/-- **n log n wires for depth-2 MOD_6 circuits deciding Sigma_3-SAT.** -/
theorem sig3_nlogn (m W J : Nat) (hW : m + 1 + 4 ≤ 2 ^ W) (a h : Nat → Nat → Nat) (r : Nat) (T : Nat → Bool)
    (hD : ∀ y : List Bool, y.length = (tB W (m + 1)).length →
      (T (md 6 (gsum (gval (tB W (m + 1)).length a h (getB y)) r)) = true ↔ Sig3Lang y))
    (hJ : 8 * 28 * 2 ^ J ≤ m + 1) :
    2 * (m + 1) * J ≤ 8 * 28 * gsum (fun i => cX (Ns a i) (tB W (m + 1)).length) r + (m + 1) := by
  have hb := LibAccDep2B2.dep2_b2 m (fun i => aP W (m + 1) (a i)) (hP W (m + 1) a h) r T J hJ (fun x => by
    rw [← gsum_congr _ _ r (fun i _ => gval_proj W (m + 1) a h x i)]
    have hy := hD (fill x (tB W (m + 1))) (len_fill _ _)
    have he : fill x (tB W (m + 1)) = encSig3 W (LibAccCoEdCnf.unitX x (m + 1) ++ LibAccB2Cnf.ctr (m + 1)) :=
      (encB_fill x (m + 1) W).symm
    rw [he] at hy
    have hi := lang_iff W _ (wfB x (m + 1) W hW)
    have hs := LibAccB2Sig3.sig3_b2 x (m + 1)
    rw [he, ← cX_sw]
    cases e : bit1 (LibAccB2Cnf.cX x (m + 1)) with
    | true => exact hy.2 (hi.2 (hs.2 e))
    | false =>
      cases hv : T (md 6 (gsum (gval (tB W (m + 1)).length a h
          (getB (encSig3 W (LibAccCoEdCnf.unitX x (m + 1) ++ LibAccB2Cnf.ctr (m + 1))))) r)) with
      | false => rfl
      | true => rw [← e]; exact (hs.1 (hi.1 (hy.1 hv))).symm)
  refine Nat.le_trans hb (Nat.add_le_add_right (Nat.mul_le_mul_left _ (gsum_le _ _ r (fun i _ => ?_))) _)
  exact cX_inj (fun p => findP p (tB W (m + 1))) _ (m + 1) (Ns a i) (fun p hp => (pos_tB W (m + 1) p hp).2)
    (fun p q hp hq e => by
      have h1 := (pos_tB W (m + 1) p hp).1
      have h2 := (pos_tB W (m + 1) q hq).1
      rw [e] at h1; rw [h1] at h2; exact Sum.inr.inj h2)

end LibAccSig3NLogN

#print axioms LibAccSig3NLogN.findP
#print axioms LibAccSig3NLogN.findP_spec
#print axioms LibAccSig3NLogN.getT_of_mem
#print axioms LibAccSig3NLogN.mem_rng
#print axioms LibAccSig3NLogN.pos_tB
#print axioms LibAccSig3NLogN.tB_lt
#print axioms LibAccSig3NLogN.cb
#print axioms LibAccSig3NLogN.sw_gsum
#print axioms LibAccSig3NLogN.gsum_add
#print axioms LibAccSig3NLogN.gsum_zero'
#print axioms LibAccSig3NLogN.beq_false_of_ne
#print axioms LibAccSig3NLogN.split_pt
#print axioms LibAccSig3NLogN.aP
#print axioms LibAccSig3NLogN.sw_proj
#print axioms LibAccSig3NLogN.hP
#print axioms LibAccSig3NLogN.gval_proj
#print axioms LibAccSig3NLogN.cX_sw
#print axioms LibAccSig3NLogN.sig3_nlogn
