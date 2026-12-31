/-
  lib/ASRing.lean — T46 shared library (G1593): the Artin–Schreier ring R[x]/(x^r − x − c), r = N + 1 ≥ 2,
  as the case g = −x − c of LibMonicQuot.qR.

    asg c           lower coefficients (−c, −1, 0, …) of x^r − x − c
    asR N c hN      CRing (TP R N)
    mono_mulA       a t^j · b t^k = ab t^(j+k)   (j + k ≤ N)
    tpowA           t^n = t^n as a monomial (n ≤ N)
    t_rA            t^r = t + c
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.MonicQuot
import lib.KumFrob

namespace LibASRing
open DetChain LibRing LibNewton LibCvAlg LibTPoly LibKumRing LibKumFrob LibMonicQuot

variable {R : Type} (K : CRing R)

/-- lower coefficients of x^r − x − c -/
def asg (c : R) : Nat → R
  | 0 => K.neg c
  | 1 => K.neg K.one
  | _ + 2 => K.zero

theorem asg_supp (N : Nat) (c : R) (hN : 1 ≤ N) : Supp K (asg K c) (N + 1) := fun i hi =>
  match i, hi with
  | 0, hi => absurd hi (Nat.not_succ_le_zero N)
  | 1, hi => absurd (Nat.le_trans hN (Nat.le_of_succ_le_succ hi)) (Nat.not_succ_le_zero 0)
  | _ + 2, _ => rfl

/-- **The Artin–Schreier ring R[x]/(x^r − x − c)**, r = N + 1, N ≥ 1. -/
def asR (N : Nat) (c : R) (hN : 1 ≤ N) : CRing (TP R N) := qR K N (asg K c) (asg_supp K N c hN)

theorem supp_mono {N k : Nat} (a : R) (hk : k ≤ N) : Supp K (shN K k (dl K a)) (N + 1) :=
  fun _ hi => shN_far K a hk hi

theorem cv_mono {N j k : Nat} (a b : R) (hj : j ≤ N) (hk : k ≤ N) (n : Nat) :
    cv K (coeff K N (mono K N j a)) (coeff K N (mono K N k b)) n = shN K (j + k) (dl K (K.mul a b)) n := by
  rw [cv_ext K n _ (shN K j (dl K a)) _ (shN K k (dl K b)) (coeff_mono K a hj) (coeff_mono K b hk), cvM]

/-- **Monomial product.** -/
theorem mono_mulA (N : Nat) (c : R) (hN : 1 ≤ N) {j k : Nat} (a b : R) (hjk : j + k ≤ N) :
    (asR K N c hN).mul (mono K N j a) (mono K N k b) = mono K N (j + k) (K.mul a b) :=
  mul_char K N (asg K c) (asg_supp K N c hN) _ _ (supp_mono K _ hjk)
    (cong_pt K _ _ (cv_mono K a b (Nat.le_trans (Nat.le_add_right j k) hjk) (Nat.le_trans (Nat.le_add_left k j) hjk)))

theorem tpowA (N : Nat) (c : R) (hN : 1 ≤ N) : ∀ n, n ≤ N → pw (asR K N c hN) (tt K N) n = mono K N n K.one
  | 0, _ => rfl
  | n + 1, hn => by
    show (asR K N c hN).mul (pw (asR K N c hN) (tt K N) n) (mono K N 1 K.one) = mono K N (n + 1) K.one
    rw [tpowA N c hN n (Nat.le_of_succ_le hn), mono_mulA K N c hN _ _ hn]
    exact mono_congr K N _ (K.one_mul K.one)

/-- **Artin–Schreier relation.** t^r = t + c. -/
theorem t_rA (N : Nat) (c : R) (hN : 1 ≤ N) :
    pw (asR K N c hN) (tt K N) (N + 1) = (asR K N c hN).add (tt K N) (mono K N 0 c) := by
  show (asR K N c hN).mul (pw (asR K N c hN) (tt K N) N) (mono K N 1 K.one) = _
  rw [tpowA K N c hN N (Nat.le_refl N)]
  have sf : Supp K (fun i => K.add (shN K 1 (dl K K.one) i) (dl K c i)) (N + 1) := fun i hi =>
    match i, hi with
    | 0, hi => absurd hi (Nat.not_succ_le_zero N)
    | 1, hi => absurd (Nat.le_trans hN (Nat.le_of_succ_le_succ hi)) (Nat.not_succ_le_zero 0)
    | _ + 2, _ => by show K.add K.zero K.zero = K.zero; lib_ring
  have hc : Cong K (asg K c) (N + 1) (cv K (coeff K N (mono K N N K.one)) (coeff K N (mono K N 1 K.one)))
      (fun i => K.add (shN K 1 (dl K K.one) i) (dl K c i)) :=
    ⟨dl K (K.mul K.one K.one), 1, fun i hi => by
      cases i with
      | zero => exact absurd hi (Nat.not_succ_le_zero 0)
      | succ _ => rfl,
     fun i => by
      rw [cv_mono K K.one K.one (Nat.le_refl N) hN i]
      show shN K (N + 1) (dl K (K.mul K.one K.one)) i
        = K.add (K.add (shN K 1 (dl K K.one) i) (dl K c i))
            (K.add (cv K (asg K c) (dl K (K.mul K.one K.one)) i) (shN K (N + 1) (dl K (K.mul K.one K.one)) i))
      rw [cv_dl_r]
      generalize shN K (N + 1) (dl K (K.mul K.one K.one)) i = X
      match i with
      | 0 => show X = K.add (K.add K.zero c) (K.add (K.mul (K.neg c) (K.mul K.one K.one)) X); lib_ring
      | 1 => show X = K.add (K.add K.one K.zero) (K.add (K.mul (K.neg K.one) (K.mul K.one K.one)) X); lib_ring
      | _ + 2 => show X = K.add (K.add K.zero K.zero) (K.add (K.mul K.zero (K.mul K.one K.one)) X); lib_ring⟩
  refine (mul_char K N (asg K c) (asg_supp K N c hN) _ _ sf hc).trans ?_
  refine build_ext N _ _ (fun m hm => ?_)
  show _ = K.add (coeff K N (mono K N 1 K.one) m) (coeff K N (mono K N 0 c) m)
  rw [coeff_mono K K.one (Nat.le_of_lt_succ (Nat.succ_le_succ hN)) m, coeff_mono K c (Nat.zero_le N) m]
  rfl

end LibASRing

#print axioms LibASRing.asR
#print axioms LibASRing.mono_mulA
#print axioms LibASRing.tpowA
#print axioms LibASRing.t_rA

#print axioms LibASRing.asg_supp
#print axioms LibASRing.supp_mono
#print axioms LibASRing.cv_mono
