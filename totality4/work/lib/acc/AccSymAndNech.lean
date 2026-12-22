/-
  lib/acc/AccSymAndNech.lean — T46 shared library, P vs NP cell 5' (round 55a): the Nechiporuk count for depth-2
  SYM∘AND circuits h(#true terms of Ts). On a block, the count at mix y z splits into the touching terms (block
  part ∧ outside part) and the non-touching terms (a number c(z) ≤ |Ts| not depending on y) (cnt_split). So a
  subfunction is fixed by the outside bits of the touching terms and c(z) written in W bits (2^W > |Ts|):
      #subfunctions on a block ≤ 2^(t_B + W)                                        (sym_block)
  with t_B the number of terms touching the block. Every term of ≤ k variables touches ≤ k blocks, so for element
  distinctness on K+1 blocks of w+u bits
      w·K·(K+1) ≤ k·|Ts| + W·(K+1)                                                  (sym_ed, sym_coed)
  — quadratic in the input length for bounded term fan-in k, and nothing once k reaches about w·K (wall W6/W4).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccRowCeil
import lib.acc.AccLocGen
import lib.acc.AccW4Sum
import lib.acc.AccGapRedNo

namespace LibAccSymAndNech
open LibAccMagNof LibAccNechSep LibAccNechCeil LibAccNechAF LibAccRowCeil LibAccNechED LibAccW5Sum LibAccLocGen

variable (inB : Nat → Bool)

/-- the outside bits of the touching terms. -/
def keyM (z : Nat → Bool) : List (List Nat) → List Bool
  | [] => []
  | T :: Ts => cond (touch inB T) (evO inB z T :: keyM z Ts) (keyM z Ts)

/-- the number of true non-touching terms. -/
def ntC (z : Nat → Bool) : List (List Nat) → Nat
  | [] => 0
  | T :: Ts => cond (touch inB T) (ntC z Ts) (ntC z Ts + cond (evO inB z T) 1 0)

/-- the count over the touching terms. -/
def tcC (y z : Nat → Bool) : List (List Nat) → Nat
  | [] => 0
  | T :: Ts => cond (touch inB T) (tcC y z Ts + cond (evI inB y T && evO inB z T) 1 0) (tcC y z Ts)

/-- the number of touching terms. -/
def nTc : List (List Nat) → Nat
  | [] => 0
  | T :: Ts => cond (touch inB T) (nTc Ts + 1) (nTc Ts)

theorem evI_nt (y : Nat → Bool) : ∀ T : List Nat, touch inB T = false → evI inB y T = true
  | [], _ => rfl
  | i :: T, h => by
    have h' : (inB i || touch inB T) = false := h
    cases hi : inB i with
    | true => rw [hi] at h'; exact Bool.noConfusion h'
    | false =>
      rw [hi] at h'
      show (cond (inB i) (y i) true && evI inB y T) = true
      rw [hi, evI_nt y T h']; rfl

theorem add_r (a b c : Nat) : a + b + c = a + c + b := Nat.add_right_comm a b c

theorem cnt_split (y z : Nat → Bool) : ∀ Ts : List (List Nat), cntT (mix inB y z) Ts = tcC inB y z Ts + ntC inB z Ts
  | [] => rfl
  | T :: Ts => by
    show cntT (mix inB y z) Ts + cond (evT (mix inB y z) T) 1 0 = tcC inB y z (T :: Ts) + ntC inB z (T :: Ts)
    rw [cnt_split y z Ts, evT_mix]
    show _ = cond (touch inB T) (tcC inB y z Ts + cond (evI inB y T && evO inB z T) 1 0) (tcC inB y z Ts) +
      cond (touch inB T) (ntC inB z Ts) (ntC inB z Ts + cond (evO inB z T) 1 0)
    cases ht : touch inB T with
    | true =>
      show tcC inB y z Ts + ntC inB z Ts + cond (evI inB y T && evO inB z T) 1 0 =
        (tcC inB y z Ts + cond (evI inB y T && evO inB z T) 1 0) + ntC inB z Ts
      exact add_r _ _ _
    | false =>
      show tcC inB y z Ts + ntC inB z Ts + cond (evI inB y T && evO inB z T) 1 0 =
        tcC inB y z Ts + (ntC inB z Ts + cond (evO inB z T) 1 0)
      rw [evI_nt inB y T ht, Nat.add_assoc]; rfl

theorem tc_key (y z1 z2 : Nat → Bool) : ∀ Ts : List (List Nat), keyM inB z1 Ts = keyM inB z2 Ts →
    tcC inB y z1 Ts = tcC inB y z2 Ts
  | [], _ => rfl
  | T :: Ts, h => by
    cases ht : touch inB T with
    | true =>
      have h' : evO inB z1 T :: keyM inB z1 Ts = evO inB z2 T :: keyM inB z2 Ts := by
        have := h; unfold keyM at this; rw [ht] at this; exact this
      show cond (touch inB T) _ _ = cond (touch inB T) _ _
      rw [ht]
      show tcC inB y z1 Ts + cond (evI inB y T && evO inB z1 T) 1 0 = tcC inB y z2 Ts + cond (evI inB y T && evO inB z2 T) 1 0
      rw [tc_key y z1 z2 Ts (List.cons.inj h').2, (List.cons.inj h').1]
    | false =>
      have h' : keyM inB z1 Ts = keyM inB z2 Ts := by
        have := h; unfold keyM at this; rw [ht] at this; exact this
      show cond (touch inB T) _ _ = cond (touch inB T) _ _
      rw [ht]
      exact tc_key y z1 z2 Ts h'

theorem len_keyM (z : Nat → Bool) : ∀ Ts : List (List Nat), (keyM inB z Ts).length = nTc inB Ts
  | [] => rfl
  | T :: Ts => by
    show (cond (touch inB T) (evO inB z T :: keyM inB z Ts) (keyM inB z Ts)).length = cond (touch inB T) (nTc inB Ts + 1) (nTc inB Ts)
    cases touch inB T with
    | true => exact congrArg (· + 1) (len_keyM z Ts)
    | false => exact len_keyM z Ts

theorem ntC_le (z : Nat → Bool) : ∀ Ts : List (List Nat), ntC inB z Ts ≤ Ts.length
  | [] => Nat.le_refl 0
  | T :: Ts => by
    show cond (touch inB T) (ntC inB z Ts) (ntC inB z Ts + cond (evO inB z T) 1 0) ≤ Ts.length + 1
    cases touch inB T with
    | true => exact Nat.le_succ_of_le (ntC_le z Ts)
    | false =>
      show ntC inB z Ts + cond (evO inB z T) 1 0 ≤ Ts.length + 1
      cases evO inB z T with
      | true => exact Nat.succ_le_succ (ntC_le z Ts)
      | false => exact Nat.le_succ_of_le (ntC_le z Ts)

theorem len_ap (a b : List Bool) : (a ++ b).length = a.length + b.length := LibAccMagNechOracle.len_app a b

/-- **Nechiporuk count for SYM∘AND on one block.** -/
theorem sym_block (F : (Nat → Bool) → Bool) (h : Nat → Bool) (Ts : List (List Nat)) (W : Nat)
    (hW : Ts.length < 2 ^ W) (hF : ∀ x, F x = h (cntT x Ts)) (Zs : List (Nat → Bool)) (hp : PW (Sub inB F) Zs) :
    Zs.length ≤ 2 ^ (nTc inB Ts + W) :=
  key_pigeon (Sub inB F) (fun z => keyM inB z Ts ++ LibAccHadAgree.binT W (ntC inB z Ts)) (nTc inB Ts + W)
    (fun z => by rw [len_ap, len_keyM, LibAccHadAgree.len_binT])
    (fun z1 z2 hs e => match hs with
      | ⟨y, hy⟩ => hy (by
        have sp := LibAccMagNechOracle.app_split _ _ _ _ ((len_keyM inB z1 Ts).trans (len_keyM inB z2 Ts).symm) e
        have hn := LibAccHadAgree.binT_inj W _ _ (Nat.lt_of_le_of_lt (ntC_le inB z1 Ts) hW)
          (Nat.lt_of_le_of_lt (ntC_le inB z2 Ts) hW) sp.2
        rw [hF, hF, cnt_split, cnt_split, tc_key inB y z1 z2 Ts sp.1, hn])) Zs hp

/-- every term of ≤ k variables: the touching counts add up to ≤ k·|Ts|. -/
def FanT (k : Nat) : List (List Nat) → Prop
  | [] => True
  | T :: Ts => T.length ≤ k ∧ FanT k Ts

theorem nTc_cons (inB : Nat → Bool) (T : List Nat) (Ts : List (List Nat)) : nTc inB (T :: Ts) = nTc inB Ts + ind (touch inB T) := by
  show cond (touch inB T) (nTc inB Ts + 1) (nTc inB Ts) = nTc inB Ts + ind (touch inB T)
  cases touch inB T <;> rfl

theorem nTc_sum (r m k : Nat) : ∀ Ts : List (List Nat), FanT k Ts → sI (fun i => nTc (inBi r i) Ts) m ≤ k * Ts.length
  | [], _ => Nat.le_of_eq (sI_zero m)
  | T :: Ts, hf => by
    rw [sI_congr _ _ (fun i => nTc_cons (inBi r i) T Ts) m, sI_add]
    show _ ≤ k * (Ts.length + 1)
    rw [Nat.left_distrib, Nat.mul_one]
    exact Nat.add_le_add (nTc_sum r m k Ts hf.2) (Nat.le_trans (touch_blocks r m T) hf.1)

/-- **Separated families on every block bound the SYM∘AND circuit.** -/
theorem sym_sum (r m a k W : Nat) (F : (Nat → Bool) → Bool) (h : Nat → Bool) (Ts : List (List Nat))
    (hk : FanT k Ts) (hW : Ts.length < 2 ^ W) (hF : ∀ x, F x = h (cntT x Ts)) (Zs : Nat → List (Nat → Bool))
    (hp : ∀ i, i < m → PW (Sub (inBi r i) F) (Zs i)) (hl : ∀ i, i < m → (Zs i).length = 2 ^ a) :
    a * m ≤ k * Ts.length + W * m := by
  have hle : ∀ i, i < m → a ≤ nTc (inBi r i) Ts + W := fun i hi =>
    LibAccEdNoLocal.pow2_le (by rw [← hl i hi]; exact sym_block (inBi r i) F h Ts W hW hF _ (hp i hi))
  have hs : sI (fun _ => a) m ≤ sI (fun i => nTc (inBi r i) Ts + W) m := LibAccGapRedNo.sI_le_lt _ _ m hle
  rw [LibAccW4Sum.sI_const, sI_add, LibAccW4Sum.sI_const, Nat.mul_comm a m, Nat.mul_comm W m] at hs
  rw [Nat.mul_comm a m, Nat.mul_comm W m]
  exact Nat.le_trans hs (Nat.add_le_add_right (nTc_sum r m k Ts hk) _)

/-- **ED needs many terms of small fan-in.** -/
theorem sym_ed (K w u k W : Nat) (hw : 0 < w) (hu : K + 1 ≤ 2 ^ u) (h : Nat → Bool) (Ts : List (List Nat))
    (hk : FanT k Ts) (hW : Ts.length < 2 ^ W) (hF : ∀ x, edB K (w + u) x = h (cntT x Ts)) :
    w * K * (K + 1) ≤ k * Ts.length + W * (K + 1) :=
  sym_sum (w + u) (K + 1) (w * K) k W (edB K (w + u)) h Ts hk hW hF (fun i => LibAccEdNoLocal.famE w u i K)
    (fun i hi => LibAccEdNoLocal.pw_famE K w u i hw hu hi) (fun i _ => LibAccEdNoLocal.len_famE w u i K)

/-- **co-ED too.** -/
theorem sym_coed (K w u k W : Nat) (hw : 0 < w) (hu : K + 1 ≤ 2 ^ u) (h : Nat → Bool) (Ts : List (List Nat))
    (hk : FanT k Ts) (hW : Ts.length < 2 ^ W) (hF : ∀ x, (!edB K (w + u) x) = h (cntT x Ts)) :
    w * K * (K + 1) ≤ k * Ts.length + W * (K + 1) :=
  sym_sum (w + u) (K + 1) (w * K) k W (fun x => !edB K (w + u) x) h Ts hk hW hF (fun i => LibAccEdNoLocal.famE w u i K)
    (fun i hi => pw_neg _ _ _ (LibAccEdNoLocal.pw_famE K w u i hw hu hi)) (fun i _ => LibAccEdNoLocal.len_famE w u i K)

end LibAccSymAndNech

#print axioms LibAccSymAndNech.evI_nt
#print axioms LibAccSymAndNech.add_r
#print axioms LibAccSymAndNech.cnt_split
#print axioms LibAccSymAndNech.tc_key
#print axioms LibAccSymAndNech.len_keyM
#print axioms LibAccSymAndNech.ntC_le
#print axioms LibAccSymAndNech.len_ap
#print axioms LibAccSymAndNech.sym_block
#print axioms LibAccSymAndNech.nTc_cons
#print axioms LibAccSymAndNech.nTc_sum
#print axioms LibAccSymAndNech.sym_sum
#print axioms LibAccSymAndNech.sym_ed
#print axioms LibAccSymAndNech.sym_coed
