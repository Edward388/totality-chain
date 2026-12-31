/-
  ym/LinkMass — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-8f): the sum over one link in ym/SmallVol from above.
  Z = Σ_u w(u) (1 − ρ (1 − re u))^M for a finite sum which is exact up to the degree M.
    T        the mean of a sequence for the binomial law with M trials and the probability p, by its recursion
    t_sq     (mean of g)² ≤ mean of g²
    t_sh     the mean of k g(k − 1) for M + 1 trials is (M + 1) p times the mean of g
    ck_le    a_k = ∫ ((1 + re)/2)^k has (k + 1)(k + 2)(k + 3) a_k² ≤ 6, from (k + 3) ∫ (1 + re)^(k+1) = (2 k + 3) ∫ (1 + re)^k (ym/PeakMom)
    z_up     **(M + 1)(M + 2)(M + 3) (2 ρ)³ Z² ≤ 6 for 0 ≤ 2 ρ ≤ 1**
  So Z is at most a constant times (ρ M)^(−3/2), the size of the volume of a ball of radius (ρ M)^(−1/2) in SU(2).
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.SmallVol
import ym.PeakSU2
import ym.WedgeLoss
import ym.R2a7Skip

namespace LinkMass

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing Open.YangMillsC.AltFact
open UVRec (of_cert to_sub nn_add)
open GaussSum CellLoss CubeMono SliceGp LinkInv
open SU2Char (cN)
open SmallVol (f0 fM)
open LinkVol (Z1)
open PeakSU2 (zs bs)
open WedgeLoss (hf)

/-! ## the binomial mean -/

section
variable (q p : Q)

def T : Nat → (Nat → Q) → Q
  | 0, g => g 0
  | M + 1, g => ratR.add (ratR.mul q (T M g)) (ratR.mul p (T M (fun k => g (k + 1))))

theorem t_cg : ∀ (M : Nat) (g g' : Nat → Q), (∀ k, g k = g' k) → T q p M g = T q p M g'
  | 0, _, _, h => h 0
  | M + 1, g, g', h => by
    show ratR.add (ratR.mul q (T q p M g)) (ratR.mul p (T q p M (fun k => g (k + 1)))) = ratR.add (ratR.mul q (T q p M g')) (ratR.mul p (T q p M (fun k => g' (k + 1))))
    rw [t_cg M g g' h, t_cg M (fun k => g (k + 1)) (fun k => g' (k + 1)) (fun k => h (k + 1))]

theorem t_ad : ∀ (M : Nat) (g g' : Nat → Q), T q p M (fun k => ratR.add (g k) (g' k)) = ratR.add (T q p M g) (T q p M g')
  | 0, _, _ => rfl
  | M + 1, g, g' => by
    show ratR.add (ratR.mul q (T q p M (fun k => ratR.add (g k) (g' k)))) (ratR.mul p (T q p M (fun k => ratR.add (g (k + 1)) (g' (k + 1))))) =
      ratR.add (ratR.add (ratR.mul q (T q p M g)) (ratR.mul p (T q p M (fun k => g (k + 1))))) (ratR.add (ratR.mul q (T q p M g')) (ratR.mul p (T q p M (fun k => g' (k + 1)))))
    rw [t_ad M g g', t_ad M (fun k => g (k + 1)) (fun k => g' (k + 1))]
    generalize T q p M g = a
    generalize T q p M g' = b
    generalize T q p M (fun k => g (k + 1)) = c
    generalize T q p M (fun k => g' (k + 1)) = d
    lib_ring

/-- k g(k − 1) -/
def sh (h : Nat → Q) : Nat → Q
  | 0 => ratR.zero
  | k + 1 => ratR.mul (cN ratR (k + 1)) (h k)

theorem t_sh : ∀ (M : Nat) (h : Nat → Q), T q p (M + 1) (sh h) = ratR.mul (cN ratR (M + 1)) (ratR.mul p (T q p M h))
  | 0, h => by
    show ratR.add (ratR.mul q ratR.zero) (ratR.mul p (ratR.mul (cN ratR (0 + 1)) (h 0))) = ratR.mul (cN ratR (0 + 1)) (ratR.mul p (h 0))
    generalize cN ratR (0 + 1) = c
    generalize h 0 = x
    lib_ring
  | M + 1, h => by
    have e : T q p (M + 1) (fun k => sh h (k + 1)) = ratR.add (T q p (M + 1) (sh (fun k => h (k + 1)))) (T q p (M + 1) h) := by
      rw [← t_ad]
      refine t_cg q p (M + 1) _ _ (fun k => ?_)
      cases k with
      | zero =>
        show ratR.mul (ratR.add ratR.one ratR.zero) (h 0) = ratR.add ratR.zero (h 0)
        generalize h 0 = x
        lib_ring
      | succ k =>
        show ratR.mul (ratR.add ratR.one (cN ratR (k + 1))) (h (k + 1)) = ratR.add (ratR.mul (cN ratR (k + 1)) (h (k + 1))) (h (k + 1))
        generalize h (k + 1) = x
        generalize cN ratR (k + 1) = c
        lib_ring
    show ratR.add (ratR.mul q (T q p (M + 1) (sh h))) (ratR.mul p (T q p (M + 1) (fun k => sh h (k + 1)))) = _
    rw [e, t_sh M h, t_sh M (fun k => h (k + 1))]
    show _ = ratR.mul (ratR.add ratR.one (cN ratR (M + 1))) (ratR.mul p (ratR.add (ratR.mul q (T q p M h)) (ratR.mul p (T q p M (fun k => h (k + 1))))))
    show ratR.add _ (ratR.mul p (ratR.add _ (ratR.add (ratR.mul q (T q p M h)) (ratR.mul p (T q p M (fun k => h (k + 1))))))) = _
    generalize T q p M h = a
    generalize T q p M (fun k => h (k + 1)) = b
    generalize cN ratR (M + 1) = c
    lib_ring

variable (q0 : ratO.le ratR.zero q) (p0 : ratO.le ratR.zero p) (e1 : ratR.add q p = ratR.one)

include q0 p0 in
theorem t_mo : ∀ (M : Nat) (g g' : Nat → Q), (∀ k, k ≤ M → ratO.le (g k) (g' k)) → ratO.le (T q p M g) (T q p M g')
  | 0, _, _, h => h 0 (Nat.le_refl 0)
  | M + 1, g, g', h => ratO.add_le_add _ _ _ _ (ExpProdTail.mul_le_l ratR ratO q q0 (t_mo M g g' (fun k hk => h k (Nat.le_succ_of_le hk))))
      (ExpProdTail.mul_le_l ratR ratO p p0 (t_mo M (fun k => g (k + 1)) (fun k => g' (k + 1)) (fun k hk => h (k + 1) (Nat.succ_le_succ hk))))

include e1 in
theorem t_c (c : Q) : ∀ M : Nat, T q p M (fun _ => c) = c
  | 0 => rfl
  | M + 1 => by
    show ratR.add (ratR.mul q (T q p M (fun _ => c))) (ratR.mul p (T q p M (fun _ => c))) = c
    rw [t_c c M]
    refine Eq.trans (b := ratR.mul (ratR.add q p) c) (by lib_ring) ?_
    rw [e1]
    exact ratR.one_mul c

include q0 p0 e1 in
/-- the square of the mean -/
theorem t_sq : ∀ (M : Nat) (g : Nat → Q), ratO.le (ratR.mul (T q p M g) (T q p M g)) (T q p M (fun k => ratR.mul (g k) (g k)))
  | 0, _ => ratO.le_refl _
  | M + 1, g => by
    have a := to_sub ratR ratO _ _ (t_sq M g)
    have b := to_sub ratR ratO _ _ (t_sq M (fun k => g (k + 1)))
    show ratO.le (ratR.mul (ratR.add (ratR.mul q (T q p M g)) (ratR.mul p (T q p M (fun k => g (k + 1))))) (ratR.add (ratR.mul q (T q p M g)) (ratR.mul p (T q p M (fun k => g (k + 1))))))
      (ratR.add (ratR.mul q (T q p M (fun k => ratR.mul (g k) (g k)))) (ratR.mul p (T q p M (fun k => ratR.mul (g (k + 1)) (g (k + 1))))))
    have d := SphPos.sq0 (ratR.add (T q p M g) (ratR.neg (T q p M (fun k => g (k + 1)))))
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ q0 a) (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ p0 b) (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ q0 p0) d))) ?_
    have eq : q = ratR.add ratR.one (ratR.neg p) := by
      rw [← e1]
      lib_ring
    generalize T q p M g = x
    generalize T q p M (fun k => g (k + 1)) = y
    generalize T q p M (fun k => ratR.mul (g k) (g k)) = u
    generalize T q p M (fun k => ratR.mul (g (k + 1)) (g (k + 1))) = v
    rw [eq]
    lib_ring

include q0 p0 e1 in
/-- a sequence of the size k^(−3) -/
theorem t_3 (M : Nat) (h : Nat → Q) (C : Q) (C0 : ratO.le ratR.zero C)
    (hh : ∀ k, k ≤ M → ratO.le (ratR.mul (cN ratR (k + 3)) (ratR.mul (cN ratR (k + 2)) (ratR.mul (cN ratR (k + 1)) (h k)))) C) :
    ratO.le (ratR.mul (cN ratR (M + 3)) (ratR.mul p (ratR.mul (cN ratR (M + 2)) (ratR.mul p (ratR.mul (cN ratR (M + 1)) (ratR.mul p (T q p M h))))))) C := by
  have a := t_mo q p q0 p0 (M + 3) (sh (sh (sh h))) (fun _ => C) (fun k hk => by
    have z : ∀ x : Q, ratR.mul x ratR.zero = ratR.zero := fun x => by lib_ring
    match k, hk with
    | 0, _ => exact C0
    | 1, _ =>
      show ratO.le (ratR.mul (cN ratR (0 + 1)) ratR.zero) C
      rw [z]
      exact C0
    | 2, _ =>
      show ratO.le (ratR.mul (cN ratR (1 + 1)) (ratR.mul (cN ratR (0 + 1)) ratR.zero)) C
      rw [z, z]
      exact C0
    | k + 3, hk => exact hh k (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hk))))
  rw [t_c q p e1, t_sh, t_sh, t_sh] at a
  exact a
end

/-! ## the moments of (1 + re)/2 -/

theorem hh1 : ratR.add hf hf = ratR.one := WedgeLoss.hf2

section
variable (w : Un ratR → Q) (l : List (Un ratR)) (D : Nat) (hx : ChiExp.Exa w l D)

theorem ev_zs (ρ : Nat → Q) : ∀ j, evMono ρ (zs j) = PolyCut.pw ratR (ρ 0) j
  | 0 => rfl
  | j + 1 => congrArg (ratR.mul (ρ 0)) (ev_zs ρ j)

include hx in
theorem m_x (j : Nat) (h : j ≤ D) : I ratR w l (fun u => PolyCut.pw ratR u.1.w j) = bs j := by
  rw [← HaarChi.mo_z j]
  refine hx _ [(oneQ, zs j)] (fun t ht v hv => ?_) (fun t ht => ?_) (fun u => ?_)
  · cases ht with
    | head =>
      rw [PeakSU2.zs_mem j v hv]
      decide
    | tail _ h => nomatch h
  · cases ht with
    | head => exact Nat.le_trans (Nat.le_of_eq (HaarChi.zs_len j)) h
    | tail _ h => nomatch h
  · show _ = ratR.add (ratR.mul ratR.one (evMono (co u.1) (zs j))) ratR.zero
    rw [ev_zs]
    show PolyCut.pw ratR u.1.w j = ratR.add (ratR.mul ratR.one (PolyCut.pw ratR u.1.w j)) ratR.zero
    generalize PolyCut.pw ratR u.1.w j = x
    lib_ring

include hx in
theorem m_b : ∀ n j, n + j ≤ D → I ratR w l (fun u => ratR.mul (PolyCut.pw ratR (ratR.add ratR.one u.1.w) n) (PolyCut.pw ratR u.1.w j)) = PeakMom.B ratR bs n j
  | 0, j, h => (I_cg ratR w l _ _ (fun u => ratR.one_mul _)).trans (m_x w l D hx j (Nat.le_trans (Nat.le_of_eq (Nat.zero_add j).symm) h))
  | n + 1, j, h => by
    show _ = ratR.add (PeakMom.B ratR bs n j) (PeakMom.B ratR bs n (j + 1))
    rw [← m_b n j (Nat.le_trans (Nat.add_le_add_right (Nat.le_succ n) j) h), ← m_b n (j + 1) (Nat.le_trans (Nat.le_of_eq (by lib_nat)) h), ← I_ad]
    refine I_cg ratR w l _ _ (fun u => ?_)
    show ratR.mul (ratR.mul (ratR.add ratR.one u.1.w) (PolyCut.pw ratR (ratR.add ratR.one u.1.w) n)) (PolyCut.pw ratR u.1.w j) =
      ratR.add (ratR.mul (PolyCut.pw ratR (ratR.add ratR.one u.1.w) n) (PolyCut.pw ratR u.1.w j)) (ratR.mul (PolyCut.pw ratR (ratR.add ratR.one u.1.w) n) (ratR.mul u.1.w (PolyCut.pw ratR u.1.w j)))
    generalize PolyCut.pw ratR (ratR.add ratR.one u.1.w) n = a
    generalize PolyCut.pw ratR u.1.w j = b
    generalize u.1.w = x
    lib_ring

/-- ∫ ((1 + re)/2)^k -/
def ck (k : Nat) : Q := I ratR w l (fun u => PolyCut.pw ratR (ratR.mul hf (ratR.add ratR.one u.1.w)) k)

include hx in
theorem ck_b (k : Nat) (h : k ≤ D) : ck w l k = ratR.mul (PolyCut.pw ratR hf k) (PeakMom.B ratR bs k 0) := by
  rw [← m_b w l D hx k 0 h, ← I_c]
  refine I_cg ratR w l _ _ (fun u => ?_)
  rw [SmallVol.pw_mu]
  show _ = ratR.mul _ (ratR.mul _ ratR.one)
  generalize PolyCut.pw ratR hf k = a
  generalize PolyCut.pw ratR (ratR.add ratR.one u.1.w) k = b
  lib_ring

include hx in
/-- 2 (k + 3) a_(k+1) = (2 k + 3) a_k -/
theorem ck_s (k : Nat) (h : k + 1 ≤ D) : ratR.mul (ratR.add (cN ratR (k + 3)) (cN ratR (k + 3))) (ck w l (k + 1)) = ratR.mul (cN ratR (2 * k + 3)) (ck w l k) := by
  rw [ck_b w l D hx (k + 1) h, ck_b w l D hx k (Nat.le_trans (Nat.le_succ k) h)]
  have s := PeakMom.peak_step ratR bs PeakSU2.mom_su2 k
  show ratR.mul (ratR.add (cN ratR (k + 3)) (cN ratR (k + 3))) (ratR.mul (ratR.mul hf (PolyCut.pw ratR hf k)) (PeakMom.B ratR bs (k + 1) 0)) = _
  refine Eq.trans (b := ratR.mul (ratR.mul (ratR.add hf hf) (PolyCut.pw ratR hf k)) (ratR.mul (cN ratR (k + 3)) (PeakMom.B ratR bs (k + 1) 0))) ?_ ?_
  · generalize cN ratR (k + 3) = c
    generalize PolyCut.pw ratR hf k = x
    generalize PeakMom.B ratR bs (k + 1) 0 = y
    generalize hf = z
    lib_ring
  · rw [s, hh1]
    generalize cN ratR (2 * k + 3) = c
    generalize PolyCut.pw ratR hf k = x
    generalize PeakMom.B ratR bs k 0 = y
    lib_ring
end

/-- one step for the squares, with a1 (2 a3)² = A² a4 + 3 κ -/
theorem stp (a1 a2 a3 a4 A s t X Y : Q) (F0 : YMChain.Pos ratR ratO (ratR.mul a1 (ratR.mul (ratR.add a3 a3) (ratR.add a3 a3))))
    (h4 : ratO.le ratR.zero a4) (s0 : ratO.le ratR.zero s) (t0 : ratO.le ratR.zero t)
    (k1 : ratR.mul a1 (ratR.mul (ratR.add a3 a3) (ratR.add a3 a3)) = ratR.add (ratR.mul (ratR.mul A A) a4) t)
    (r : ratR.mul (ratR.add a3 a3) Y = ratR.mul A X) (h : ratO.le (ratR.mul a3 (ratR.mul a2 (ratR.mul a1 (ratR.mul X X)))) s) :
    ratO.le (ratR.mul a4 (ratR.mul a3 (ratR.mul a2 (ratR.mul Y Y)))) s := by
  refine R2a7Skip.cancel ratR ratO _ _ _ F0 ?_
  have e : ratR.mul (ratR.mul a1 (ratR.mul (ratR.add a3 a3) (ratR.add a3 a3))) (ratR.mul a4 (ratR.mul a3 (ratR.mul a2 (ratR.mul Y Y)))) =
      ratR.mul (ratR.mul a1 (ratR.mul a4 (ratR.mul a3 a2))) (ratR.mul (ratR.mul (ratR.add a3 a3) Y) (ratR.mul (ratR.add a3 a3) Y)) := by
    generalize ratR.add a3 a3 = B
    lib_ring
  rw [e, r, k1]
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (SphPos.sq0 A) h4) (to_sub ratR ratO _ _ h)) (ratO.mul_nonneg _ _ t0 s0)) ?_
  lib_ring

theorem c3 : cN ratR 3 = ratR.add ratR.one (ratR.add ratR.one ratR.one) := by decide

section
variable (w : Un ratR → Q) (l : List (Un ratR)) (D : Nat) (hx : ChiExp.Exa w l D) (w1 : sm ratR w l = ratR.one)

include w1 in
theorem ck_0 : ck w l 0 = ratR.one := by
  refine Eq.trans (sm_cg ratR _ w (fun u => ?_) l) w1
  show ratR.mul (w u) ratR.one = w u
  generalize w u = x
  lib_ring

include hx w1 in
/-- **the size of the moments** -/
theorem ck_le : ∀ k, k ≤ D → ratO.le (ratR.mul (cN ratR (k + 3)) (ratR.mul (cN ratR (k + 2)) (ratR.mul (cN ratR (k + 1)) (ratR.mul (ck w l k) (ck w l k))))) (cN ratR 6)
  | 0, _ => by
    rw [ck_0 w l w1]
    exact R2aAbs.leq ratR ratO _ _ (by decide)
  | k + 1, h => by
    have ih := ck_le k (Nat.le_trans (Nat.le_succ k) h)
    have r := ck_s w l D hx k h
    have κ0 : ratO.le ratR.zero (cN ratR k) := SU2CharExp.cN_nn ratR ratO one_nn k
    have pn : ∀ n, YMChain.Pos ratR ratO (cN ratR (n + 1)) := fun n => SU2CharExp.pos_of_ge_one ratR ratO one_nn HaarGenS.one_ne _ (Nat.succ_le_succ (Nat.zero_le n))
    have e6 : cN ratR ((k + 1) * ((k + 3 + (k + 3)) * (k + 3 + (k + 3)))) = ratR.mul (cN ratR (k + 1)) (ratR.mul (ratR.add (cN ratR (k + 3)) (cN ratR (k + 3))) (ratR.add (cN ratR (k + 3)) (cN ratR (k + 3)))) := by
      rw [SU2CharExp.cN_mul, SU2CharExp.cN_mul, SU2Char.cN_add ratR (k + 3) (k + 3)]
    refine stp (cN ratR (k + 1)) (cN ratR (k + 2)) (cN ratR (k + 3)) (cN ratR (k + 4)) (cN ratR (2 * k + 3)) (cN ratR 6) (ratR.mul (cN ratR 3) (cN ratR k)) (ck w l k) (ck w l (k + 1))
      ?_ (pn (k + 3)).1 (SU2CharExp.cN_nn ratR ratO one_nn 6) (ratO.mul_nonneg _ _ (SU2CharExp.cN_nn ratR ratO one_nn 3) κ0) ?_ r ih
    · rw [← e6]
      refine SU2CharExp.pos_of_ge_one ratR ratO one_nn HaarGenS.one_ne _ ?_
      have a : 1 ≤ k + 3 + (k + 3) := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le (k + 2))) (Nat.le_add_right (k + 3) (k + 3))
      exact Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le k)) (Nat.mul_le_mul a a)
    · rw [← e6, ← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul, ← SU2Char.cN_add]
      exact congrArg (cN ratR) (by lib_nat)

/-! ## the sum over one link -/

variable (ρ : Q)

/-- 1 − 2 ρ -/
def qo : Q := ratR.add ratR.one (ratR.neg (ratR.add ρ ρ))

theorem f0_x (x : Q) : f0 ρ x = ratR.add (qo ρ) (ratR.mul (ratR.add ρ ρ) (ratR.mul hf (ratR.add ratR.one x))) := by
  have a : ratR.mul (ratR.add ρ ρ) (ratR.mul hf (ratR.add ratR.one x)) = ratR.mul (ratR.add hf hf) (ratR.mul ρ (ratR.add ratR.one x)) := by
    generalize hf = z
    lib_ring
  rw [a, hh1]
  unfold f0 qo
  lib_ring

theorem z_t : ∀ M k, I ratR w l (fun u => ratR.mul (fM ρ M u.1.w) (PolyCut.pw ratR (ratR.mul hf (ratR.add ratR.one u.1.w)) k)) = T (qo ρ) (ratR.add ρ ρ) M (fun j => ck w l (k + j))
  | 0, k => I_cg ratR w l _ _ (fun u => ratR.one_mul _)
  | M + 1, k => by
    show _ = ratR.add (ratR.mul (qo ρ) (T (qo ρ) (ratR.add ρ ρ) M (fun j => ck w l (k + j)))) (ratR.mul (ratR.add ρ ρ) (T (qo ρ) (ratR.add ρ ρ) M (fun j => ck w l (k + (j + 1)))))
    rw [t_cg _ _ M (fun j => ck w l (k + (j + 1))) (fun j => ck w l (k + 1 + j)) (fun j => congrArg (ck w l) (by lib_nat)), ← z_t M k, ← z_t M (k + 1), ← I_c, ← I_c, ← I_ad]
    refine I_cg ratR w l _ _ (fun u => ?_)
    show ratR.mul (ratR.mul (f0 ρ u.1.w) (fM ρ M u.1.w)) (PolyCut.pw ratR (ratR.mul hf (ratR.add ratR.one u.1.w)) k) =
      ratR.add (ratR.mul (qo ρ) (ratR.mul (fM ρ M u.1.w) (PolyCut.pw ratR (ratR.mul hf (ratR.add ratR.one u.1.w)) k)))
        (ratR.mul (ratR.add ρ ρ) (ratR.mul (fM ρ M u.1.w) (ratR.mul (ratR.mul hf (ratR.add ratR.one u.1.w)) (PolyCut.pw ratR (ratR.mul hf (ratR.add ratR.one u.1.w)) k))))
    rw [f0_x]
    generalize fM ρ M u.1.w = F
    generalize ratR.mul hf (ratR.add ratR.one u.1.w) = x
    generalize PolyCut.pw ratR x k = y
    generalize qo ρ = c
    lib_ring

include hx w1 in
/-- **the sum over one link** -/
theorem z_up (ρ0 : ratO.le ratR.zero ρ) (ρ2 : ratO.le (ratR.add ρ ρ) ratR.one) (M : Nat) (hM : M ≤ D) :
    ratO.le (ratR.mul (cN ratR (M + 3)) (ratR.mul (ratR.add ρ ρ) (ratR.mul (cN ratR (M + 2)) (ratR.mul (ratR.add ρ ρ) (ratR.mul (cN ratR (M + 1)) (ratR.mul (ratR.add ρ ρ)
      (ratR.mul (Z1 ratR w l (fM ρ M)) (Z1 ratR w l (fM ρ M))))))))) (cN ratR 6) := by
  have p0 := nn_add ratR ratO _ _ ρ0 ρ0
  have q0 : ratO.le ratR.zero (qo ρ) := to_sub ratR ratO _ _ ρ2
  have e1 : ratR.add (qo ρ) (ratR.add ρ ρ) = ratR.one := by
    unfold qo
    lib_ring
  have ez : Z1 ratR w l (fM ρ M) = T (qo ρ) (ratR.add ρ ρ) M (ck w l) := by
    refine Eq.trans (I_cg ratR w l _ _ (fun u => ?_)) ((z_t w l ρ M 0).trans (t_cg _ _ M _ _ (fun j => congrArg (ck w l) (Nat.zero_add j))))
    show fM ρ M u.1.w = ratR.mul (fM ρ M u.1.w) ratR.one
    generalize fM ρ M u.1.w = x
    lib_ring
  have a := t_sq (qo ρ) (ratR.add ρ ρ) q0 p0 e1 M (ck w l)
  have b := t_3 (qo ρ) (ratR.add ρ ρ) q0 p0 e1 M (fun k => ratR.mul (ck w l k) (ck w l k)) (cN ratR 6) (SU2CharExp.cN_nn ratR ratO one_nn 6)
    (fun k hk => ck_le w l D hx w1 k (Nat.le_trans hk hM))
  have n := SU2CharExp.cN_nn ratR ratO one_nn
  have ml := fun (c : Q) (h : ratO.le ratR.zero c) {x y : Q} (g : ratO.le x y) => ExpProdTail.mul_le_l ratR ratO c h g
  rw [ez]
  exact ratO.le_trans _ _ _ (ml _ (n _) (ml _ p0 (ml _ (n _) (ml _ p0 (ml _ (n _) (ml _ p0 a)))))) b
end

end LinkMass

#print axioms LinkMass.t_sq
#print axioms LinkMass.t_sh
#print axioms LinkMass.ck_le
#print axioms LinkMass.z_up
