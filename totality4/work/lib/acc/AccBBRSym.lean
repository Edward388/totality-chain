/-
  lib/acc/AccBBRSym.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 196 (wall W34a, the
  upper side closed for symmetric gates): the Barrington–Beigel–Rudich count function has binomial degree
  (2^a − 1) + (3^b − 1) (dg_bb, deg2_pp, deg3_pp; lib/acc/AccBinDeg), so by Newton's form it is a symmetric MOD_6
  gate of that degree, and it computes AND_n for every n < 2^a 3^b (bbr_and; lib/acc/AccBBR). With
  lib/acc/AccMod6SymUB.sym_ub this pins the symmetric threshold between both sides: degree about 2√n suffices.
    C_ch, dg_le, dg_lift, deg2, deg3, dgC, dg_q2, dg_q3, dg_bb, deg2_pp, deg3_pp, gen, bsr, len_gen, pSo_gen, bsr_top,
    bs_bsr, bbr_and
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccBBR
import lib.acc.AccBinDeg
import lib.acc.AccMod6SymUB

namespace LibAccBBRSym
open LibMod LibBinom LibAccLucasB LibAccBBR LibAccBinDeg LibAccMod6Sym LibAccMod6SymUB LibAccMod6Cheap LibAccModOr

theorem C_ch : ∀ n k, C n k = ch n k
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | n + 1, k + 1 => by
    show C n k + C n (k + 1) = ch n k + ch n (k + 1)
    rw [C_ch n k, C_ch n (k + 1)]

theorem dg_le (d : Nat) (f : Nat → Nat) (h : Dg d f) : ∀ k, Dg (d + k) f
  | 0 => h
  | k + 1 => dg_mono (d + k) f (dg_le d f h k)

theorem dg_lift {d d' : Nat} (f : Nat → Nat) (hle : d ≤ d') (h : Dg d f) : Dg d' f :=
  match Nat.le.dest hle with
  | ⟨k, e⟩ => e ▸ dg_le d f h k

def deg2 : Nat → Nat
  | 0 => 0
  | a + 1 => deg2 a + pp 2 a

def deg3 : Nat → Nat
  | 0 => 0
  | b + 1 => deg3 b + (pp 3 b + pp 3 b)

theorem dgC (u : Nat) : Dg u (fun c => C c u) :=
  dg_congr u (fun c => ch c u) _ (fun c => (C_ch c u).symm) (dg_ch u)

theorem dg_q2 : ∀ a, Dg (deg2 a) (fun c => q2 c a)
  | 0 => fun _ => rfl
  | a + 1 =>
    dg_mul (deg2 a) (pp 2 a) (fun c => q2 c a) (fun c => 1 + C c (pp 2 a)) (dg_q2 a)
      (dg_add (pp 2 a) _ _ (dg_const 1 _) (dgC (pp 2 a)))

theorem dg_q3 : ∀ b, Dg (deg3 b) (fun c => q3 c b)
  | 0 => fun _ => rfl
  | b + 1 =>
    dg_mul (deg3 b) (pp 3 b + pp 3 b) (fun c => q3 c b) (fun c => 1 + 2 * (C c (pp 3 b) * C c (pp 3 b))) (dg_q3 b)
      (dg_add (pp 3 b + pp 3 b) _ _ (dg_const 1 _)
        (dg_smul 2 _ _ (dg_mul (pp 3 b) (pp 3 b) _ _ (dgC (pp 3 b)) (dgC (pp 3 b)))))

/-- **The BBR count function has binomial degree deg2 a + deg3 b.** -/
theorem dg_bb (a b : Nat) : Dg (deg2 a + deg3 b) (fun c => bb a b c) :=
  dg_add (deg2 a + deg3 b) (fun c => 3 * (1 + q2 c a)) (fun c => 4 * (2 + q3 c b))
    (dg_lift _ (Nat.le_add_right (deg2 a) (deg3 b))
      (dg_smul 3 _ _ (dg_add (deg2 a) _ _ (dg_const 1 _) (dg_q2 a))))
    (dg_lift _ (Nat.le_add_left (deg3 b) (deg2 a))
      (dg_smul 4 _ _ (dg_add (deg3 b) _ _ (dg_const 2 _) (dg_q3 b))))

theorem deg2_pp : ∀ a, deg2 a + 1 = pp 2 a
  | 0 => rfl
  | a + 1 => by
    show deg2 a + pp 2 a + 1 = 2 * pp 2 a
    have e : deg2 a + pp 2 a + 1 = (deg2 a + 1) + pp 2 a := by
      generalize deg2 a = X; generalize pp 2 a = P; lib_nat
    rw [e, deg2_pp a]
    generalize pp 2 a = P; lib_nat

theorem deg3_pp : ∀ b, deg3 b + 1 = pp 3 b
  | 0 => rfl
  | b + 1 => by
    show deg3 b + (pp 3 b + pp 3 b) + 1 = 3 * pp 3 b
    have e : deg3 b + (pp 3 b + pp 3 b) + 1 = (deg3 b + 1) + (pp 3 b + pp 3 b) := by
      generalize deg3 b = X; generalize pp 3 b = P; lib_nat
    rw [e, deg3_pp b]
    generalize pp 3 b = P; lib_nat

/-- the coefficient list q (o+1), …, q (o+k). -/
def gen (q : Nat → Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, o => q (o + 1) :: gen q k (o + 1)

def bsr (q : Nat → Nat) (c : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, o => q (o + 1) * ch c (o + 1) + bsr q c k (o + 1)

theorem len_gen (q : Nat → Nat) : ∀ k o, (gen q k o).length = k
  | 0, _ => rfl
  | k + 1, o => congrArg (· + 1) (len_gen q k (o + 1))

theorem pSo_gen (q : Nat → Nat) (c : Nat) : ∀ k o, pSo (gen q k o) o c = bsr q c k o
  | 0, _ => rfl
  | k + 1, o => by
    show q (o + 1) * ch c (o + 1) + pSo (gen q k (o + 1)) (o + 1) c = q (o + 1) * ch c (o + 1) + bsr q c k (o + 1)
    rw [pSo_gen q c k (o + 1)]

theorem bsr_top (q : Nat → Nat) (c : Nat) : ∀ k o, bsr q c (k + 1) o = bsr q c k o + q (o + k + 1) * ch c (o + k + 1)
  | 0, o => Nat.add_comm _ _
  | k + 1, o => by
    show q (o + 1) * ch c (o + 1) + bsr q c (k + 1) (o + 1)
      = q (o + 1) * ch c (o + 1) + bsr q c k (o + 1) + q (o + (k + 1) + 1) * ch c (o + (k + 1) + 1)
    rw [bsr_top q c k (o + 1)]
    have e : o + 1 + k + 1 = o + (k + 1) + 1 := by lib_nat
    rw [e]
    generalize q (o + (k + 1) + 1) * ch c (o + (k + 1) + 1) = Z
    generalize bsr q c k (o + 1) = Y
    generalize q (o + 1) * ch c (o + 1) = X
    lib_nat

theorem bs_bsr (q : Nat → Nat) (c : Nat) : ∀ d, bs q d c = q 0 + bsr q c d 0
  | 0 => rfl
  | d + 1 => by
    have t := bsr_top q c d 0
    rw [Nat.zero_add] at t
    show bs q d c + q (d + 1) * ch c (d + 1) = q 0 + bsr q c (d + 1) 0
    rw [t, bs_bsr q c d]
    generalize q (d + 1) * ch c (d + 1) = Z
    generalize bsr q c d 0 = Y
    generalize q 0 = X
    lib_nat

/-- **BBR: a symmetric MOD_6 gate of degree (2^a − 1) + (3^b − 1) computes AND_n for every n < 2^a 3^b.** -/
theorem bbr_and (a b n : Nat) (hn : n < pp 2 a * pp 3 b) :
    ∃ cs : List Nat, cs.length = deg2 a + deg3 b ∧ ∀ x, (md 6 (pS cs (cnt0 x n)) = 0 ↔ andN x n = true) := by
  obtain ⟨q, hq⟩ := newton (deg2 a + deg3 b) (fun c => bb a b c) (dg_bb a b)
  have h6 : 0 < 6 := by decide
  have q0 : md 6 (q 0) = 0 := by
    have t := hq 0
    rw [bs_zero] at t
    rw [← t]; exact bb_zero a b
  have key : ∀ c, md 6 (pS (gen q (deg2 a + deg3 b) 0) c) = md 6 (bb a b c) := by
    intro c
    show md 6 (pSo (gen q (deg2 a + deg3 b) 0) 0 c) = md 6 (bb a b c)
    rw [pSo_gen, hq c, bs_bsr, md_add h6 (q 0), q0, Nat.zero_add, md_md h6]
  refine ⟨gen q (deg2 a + deg3 b) 0, len_gen q _ 0, fun x => ⟨fun hz => ?_, fun ha => ?_⟩⟩
  · rw [key] at hz
    have hc : cnt0 x n < pp 2 a * pp 3 b := Nat.lt_of_le_of_lt (cnt_le x n) hn
    match e : cnt0 x n with
    | 0 => exact (cnt_zero x n).mp e
    | m + 1 =>
      rw [e] at hz hc
      exact absurd hz (bb_ne a b (m + 1) (Nat.succ_pos m) hc)
  · rw [key, (cnt_zero x n).mpr ha]
    exact bb_zero a b

end LibAccBBRSym

#print axioms LibAccBBRSym.C_ch
#print axioms LibAccBBRSym.dg_le
#print axioms LibAccBBRSym.dg_lift
#print axioms LibAccBBRSym.dgC
#print axioms LibAccBBRSym.dg_q2
#print axioms LibAccBBRSym.dg_q3
#print axioms LibAccBBRSym.dg_bb
#print axioms LibAccBBRSym.deg2_pp
#print axioms LibAccBBRSym.deg3_pp
#print axioms LibAccBBRSym.len_gen
#print axioms LibAccBBRSym.pSo_gen
#print axioms LibAccBBRSym.bsr_top
#print axioms LibAccBBRSym.bs_bsr
#print axioms LibAccBBRSym.bbr_and
