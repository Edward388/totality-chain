/-
  lang/FinHasseD — T43, cycle 116: the Hasse invariant of every sextic twist y² = x³ + D over 𝔽_q, q ≡ 1 (mod 6).

  For an FF with h = (q − 1)/2 = 3k + 3:
    ps_zero, ps_low3, ps_top3, ps_high3   Σ_x x^e = 0 (e = 0 and 1 ≤ e ≤ q − 2), −1 (e = q − 1), 0 (q ≤ e ≤ 2q − 3)
    T3F, T3_cons, T3_zero, skip3_many     one binomial coefficient at a time (port of HasseEisen)
    fin_hasseD     Σ_x (x³ + D)^h = −C(3k + 3, 2k + 2) D^(k+1)   in the field  (D^((q−1)/6))
  Over 𝔽_{p²} (p ≡ 1 mod 3) this is the input, with Lucas, for a(𝔽_{p²}) = a_p² − 2p for y² = x³ + 1.

  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import lang.FinHasse3

namespace FinHasseD

open FTAChain YMChain Frobenius FinField HasseCM

variable {R : Type} [DecidableEq R] (F : FF R)

def ev3F (D x : R) (cs : List Nat) : R := ev F.K (pw F.K x 3) D cs

def T3F (D : R) (e : Nat) (cs : List Nat) : R :=
  sumK F.K (fun x => F.K.mul (pw F.K x e) (ev3F F D x cs)) F.els

theorem T3_cons (e c : Nat) (cs : List Nat) :
    T3F F D e (c :: cs) = F.K.add (F.K.mul (nsm F.K c (pw F.K D cs.length)) (FinHasse.psF F e)) (T3F F D (e + 3) cs) := by
  have pt : ∀ x : R, F.K.mul (pw F.K x e) (ev3F F D x (c :: cs))
      = F.K.add (F.K.mul (nsm F.K c (pw F.K D cs.length)) (pw F.K x e)) (F.K.mul (pw F.K x (e + 3)) (ev3F F D x cs)) := fun x => by
    show F.K.mul (pw F.K x e) (F.K.add (nsm F.K c (pw F.K D cs.length)) (F.K.mul (pw F.K x 3) (ev3F F D x cs))) = _
    rw [F.K.distrib, F.K.mul_comm (pw F.K x e) (nsm F.K c _), ← F.K.mul_assoc, ← pw_add' F.K x e 3]
  show sumK F.K _ _ = _
  rw [sumK_ext F.K _ _ pt, sumK_add, ← mul_sumK]
  rfl

theorem T3_nil (e : Nat) : T3F F D e [] = F.K.zero := by
  show sumK F.K (fun x => F.K.mul (pw F.K x e) F.K.zero) _ = _
  rw [sumK_ext F.K _ (fun _ => F.K.zero) (fun x => DetChain.mul_zero F.K _), FinHasse.sumK_zero' F]

theorem idx3' (e i : Nat) : e + 3 + 3 * i = e + 3 * (i + 1) := by lib_nat

theorem T3_zero : ∀ (cs : List Nat) (e : Nat), (∀ i, i < cs.length → FinHasse.psF F (e + 3 * i) = F.K.zero) → T3F F D e cs = F.K.zero
  | [], e, _ => T3_nil F e
  | c :: cs, e, h => by
    have h0 : FinHasse.psF F e = F.K.zero := h 0 (Nat.zero_lt_succ _)
    rw [T3_cons, h0, DetChain.mul_zero, F.K.zero_add]
    exact T3_zero cs (e + 3) (fun i hi => by rw [idx3']; exact h (i + 1) (Nat.succ_lt_succ hi))

theorem skip3_many (n m : Nat) : ∀ (i j e : Nat), (∀ i', i' < i → FinHasse.psF F (e + 3 * i') = F.K.zero) →
    T3F F D e (Frobenius.listC n j (i + m)) = T3F F D (e + 3 * i) (Frobenius.listC n (j + i) m)
  | 0, j, e, _ => by rw [Nat.zero_add]; rfl
  | i + 1, j, e, h => by
    rw [Nat.succ_add]
    show T3F F D e (Frobenius.C n j :: Frobenius.listC n (j + 1) (i + m)) = _
    have h0 : FinHasse.psF F e = F.K.zero := h 0 (Nat.zero_lt_succ _)
    rw [T3_cons, h0, DetChain.mul_zero, F.K.zero_add,
      skip3_many n m i (j + 1) (e + 3) (fun i' hi' => by rw [idx3']; exact h (i' + 1) (Nat.succ_lt_succ hi')),
      idx3', Nat.add_assoc j 1 i, Nat.add_comm 1 i]

theorem fin_hasseD (D : R) (k : Nat) (hk : F.h = 3 * k + 3) :
    sumK F.K (fun x => pw F.K (F.K.add (pw F.K x 3) D) (3 * k + 3)) F.els
      = F.K.neg (nsm F.K (Frobenius.C (3 * k + 3) (2 * k + 2)) (pw F.K D (k + 1))) := by
  have eA : sumK F.K (fun x => pw F.K (F.K.add (pw F.K x 3) D) (3 * k + 3)) F.els
      = T3F F D 0 (Frobenius.row (3 * k + 3)) :=
    sumK_ext F.K _ _ (fun x => by
      show _ = F.K.mul F.K.one (ev3F F D x (Frobenius.row (3 * k + 3)))
      rw [F.K.one_mul, ev3F, ev_row]) _
  rw [eA, Frobenius.row_eq, show 3 * k + 3 + 1 = (2 * k + 2) + (k + 2) by lib_nat,
    skip3_many F (3 * k + 3) (k + 2) (2 * k + 2) 0 0 (fun i' hi' => by
      cases i' with
      | zero => exact FinHasse3.ps_zero F
      | succ i'' =>
        apply FinHasse3.ps_low3 F k hk
        · rw [show 0 + 3 * (i'' + 1) = 1 + (3 * i'' + 2) by lib_nat]; exact Nat.le_add_right 1 _
        · have hi : i'' ≤ 2 * k := Nat.le_of_succ_le_succ (Nat.le_of_lt_succ hi')
          have a : 0 + 3 * (i'' + 1) ≤ 0 + 3 * (2 * k + 1) := Nat.add_le_add_left (Nat.mul_le_mul_left 3 (Nat.succ_le_succ hi)) 0
          exact Nat.le_trans a (by rw [show 0 + 3 * (2 * k + 1) = 6 * k + 3 by lib_nat]; exact Nat.le_succ_of_le (Nat.le_succ _)))]
  rw [show 0 + (2 * k + 2) = 2 * k + 2 by lib_nat]
  show T3F F D (0 + 3 * (2 * k + 2)) (Frobenius.C (3 * k + 3) (2 * k + 2) :: Frobenius.listC (3 * k + 3) (2 * k + 2 + 1) (k + 1)) = _
  rw [T3_cons, show 0 + 3 * (2 * k + 2) = (6 * k + 5) + 1 by lib_nat, FinHasse3.ps_top3 F k hk,
    T3_zero F _ _ (fun i hi => by
      rw [Frobenius.len_listC] at hi
      rw [show (6 * k + 5) + 1 + 3 + 3 * i = (6 * k + 5) + 1 + (3 * i + 3) by lib_nat]
      apply FinHasse3.ps_high3 F k hk
      · exact Nat.le_add_left 1 _
      · have a : 3 * i + 3 ≤ 3 * k + 3 := Nat.add_le_add_right (Nat.mul_le_mul_left 3 (Nat.le_of_lt_succ hi)) 3
        exact Nat.le_trans a (by rw [show 6 * k + 5 = (3 * k + 3) + (3 * k + 2) by lib_nat]; exact Nat.le_add_right _ _)),
    DetChain.add_zero', mul_neg_r F.K, F.K.mul_comm _ F.K.one, F.K.one_mul, Frobenius.len_listC]

end FinHasseD

#print axioms FinHasseD.T3_cons
#print axioms FinHasseD.T3_nil
#print axioms FinHasseD.idx3'
#print axioms FinHasseD.T3_zero
#print axioms FinHasseD.skip3_many
#print axioms FinHasseD.fin_hasseD
