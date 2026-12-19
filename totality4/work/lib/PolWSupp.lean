/-
  lib/PolWSupp.lean — T46 shared library: interleaved variables, support and ring homomorphisms for window 1's
  normalised integer polynomial lists (sixth step of the open step L-WITTPOLY; lib/PolWEval, lib/PolWMul).
    inter                                 X_i = a i, Y_i = b i (as in lang/WittPoly, verbatim)
    inter_even, inter_odd                 inter a b (2i) = a i,  inter a b (2i+1) = b i
    eval_xW, eval_yW                      evalW (inter a b) (xW i) = a i, … (b i)
    suppOK B f                            every monomial of f has at most B exponents (a Bool test)
    eval_supp                             evaluations agree when the points agree below B
    hm_intK, hm_evalW                     a ring homomorphism commutes with evaluation
    inter_agree                           inter a b and inter a' b' agree below 2(n+1) when a, a' and b, b' agree below n+1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolWRec
import lib.NatModBridge
import lib.RingHm

namespace LibPolWSupp
open DetChain LibRing LibCastZ LibPolWEval LibPolWMul LibRingHm LibMod LibNatMod

/-- interleave a, b as X_i = a i, Y_i = b i (as in lang/WittPoly). -/
def inter {R : Type} (a b : Nat → R) : Nat → R := fun k => if k % 2 == 0 then a (k / 2) else b (k / 2)

def xW (i : Nat) : PolW := varW (2 * i)
def yW (i : Nat) : PolW := varW (2 * i + 1)

theorem two_pos : 0 < 2 := Nat.succ_pos 1

theorem mod_even (i : Nat) : (2 * i) % 2 = 0 := by
  rw [mod_eq_md two_pos]; exact (md_unique two_pos (by lib_nat : 2 * i = 2 * i + 0)).1

theorem div_even (i : Nat) : (2 * i) / 2 = i := by
  rw [div_eq_dv two_pos]; exact (md_unique two_pos (by lib_nat : 2 * i = 2 * i + 0)).2

theorem mod_odd (i : Nat) : (2 * i + 1) % 2 = 1 := by
  rw [mod_eq_md two_pos]; exact (md_unique (Nat.lt_succ_self 1) (by lib_nat : 2 * i + 1 = 2 * i + 1)).1

theorem div_odd (i : Nat) : (2 * i + 1) / 2 = i := by
  rw [div_eq_dv two_pos]; exact (md_unique (Nat.lt_succ_self 1) (by lib_nat : 2 * i + 1 = 2 * i + 1)).2

theorem inter_even {R : Type} (a b : Nat → R) (i : Nat) : inter a b (2 * i) = a i := by
  show (if (2 * i) % 2 == 0 then a ((2 * i) / 2) else b ((2 * i) / 2)) = a i
  rw [mod_even, div_even]; rfl

theorem inter_odd {R : Type} (a b : Nat → R) (i : Nat) : inter a b (2 * i + 1) = b i := by
  show (if (2 * i + 1) % 2 == 0 then a ((2 * i + 1) / 2) else b ((2 * i + 1) / 2)) = b i
  rw [mod_odd, div_odd]; rfl

theorem half_lt (j n : Nat) (h : j < 2 * (n + 1)) : j / 2 < n + 1 := by
  cases Nat.lt_or_ge (j / 2) (n + 1) with
  | inl hl => exact hl
  | inr hg =>
    have e := div_add_mod' two_pos j
    have h2 : 2 * (j / 2) ≤ j := by
      have := Nat.le_add_right (2 * (j / 2)) (j % 2)
      rw [e] at this; exact this
    have : 2 * (n + 1) ≤ j := Nat.le_trans (Nat.mul_le_mul_left 2 hg) h2
    exact absurd (Nat.lt_of_lt_of_le h this) (Nat.lt_irrefl j)

/-- every monomial has at most B exponents. -/
def suppOK (B : Nat) : PolW → Bool
  | [] => true
  | t :: l => decide (t.1.length ≤ B) && suppOK B l

theorem suppOK_head {B : Nat} {t : MonW × Int} {l : PolW} (h : suppOK B (t :: l) = true) : t.1.length ≤ B := by
  cases hd : decide (t.1.length ≤ B) with
  | true => exact of_decide_eq_true hd
  | false =>
    have : suppOK B (t :: l) = false := by show (decide (t.1.length ≤ B) && suppOK B l) = false; rw [hd]; rfl
    rw [this] at h; exact Bool.noConfusion h

theorem suppOK_tail {B : Nat} {t : MonW × Int} {l : PolW} (h : suppOK B (t :: l) = true) : suppOK B l = true := by
  have e : decide (t.1.length ≤ B) = true := by
    cases hd : decide (t.1.length ≤ B) with
    | true => rfl
    | false =>
      have : suppOK B (t :: l) = false := by show (decide (t.1.length ≤ B) && suppOK B l) = false; rw [hd]; rfl
      rw [this] at h; exact Bool.noConfusion h
  have : suppOK B (t :: l) = suppOK B l := by show (decide (t.1.length ≤ B) && suppOK B l) = _; rw [e]; rfl
  rw [← this]; exact h

section
variable {R : Type} (K : CRing R)

theorem eval_xW (a b : Nat → R) (i : Nat) : evalW K (inter a b) (xW i) = a i :=
  (eval_varW K _ _).trans (inter_even a b i)

theorem eval_yW (a b : Nat → R) (i : Nat) : evalW K (inter a b) (yW i) = b i :=
  (eval_varW K _ _).trans (inter_odd a b i)

theorem monK_agree (x y : Nat → R) : ∀ (m : MonW) (k : Nat), (∀ j, j < k + m.length → x j = y j) → monK K x m k = monK K y m k
  | [], _, _ => rfl
  | e :: es, k, h => by
    show K.mul (powK K (x k) e) (monK K x es (k + 1)) = K.mul (powK K (y k) e) (monK K y es (k + 1))
    rw [h k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.succ_le_succ (Nat.le_add_right k es.length))),
      monK_agree x y es (k + 1) (fun j hj => h j (by
        show j < k + (es.length + 1)
        exact Nat.lt_of_lt_of_le hj (Nat.le_of_eq (by lib_nat))))]

/-- **Evaluations agree when the points agree below the support bound.** -/
theorem eval_supp (x y : Nat → R) (B : Nat) (hxy : ∀ j, j < B → x j = y j) : ∀ f : PolW, suppOK B f = true →
    evalW K x f = evalW K y f
  | [], _ => rfl
  | t :: l, h => by
    show K.add (K.mul (intK K t.2) (monK K x t.1 0)) (evalW K x l) = K.add (K.mul (intK K t.2) (monK K y t.1 0)) (evalW K y l)
    rw [monK_agree K x y t.1 0 (fun j hj => hxy j (Nat.lt_of_lt_of_le hj (by rw [Nat.zero_add]; exact suppOK_head h))),
      eval_supp x y B hxy l (suppOK_tail h)]

variable {S : Type} {L : CRing S} (φ : Hm K L)

theorem hm_natK : ∀ n, φ.f (natK K n) = natK L n
  | 0 => φ.zero
  | n + 1 => by show φ.f (K.add (natK K n) K.one) = L.add (natK L n) L.one; rw [φ.add, hm_natK n, φ.one]

theorem hm_neg (a : R) : φ.f (K.neg a) = L.neg (φ.f a) := by
  have e : L.add (φ.f a) (φ.f (K.neg a)) = L.zero := by rw [← φ.add, show K.add a (K.neg a) = K.zero by lib_ring, φ.zero]
  calc φ.f (K.neg a) = L.add (L.add (φ.f a) (φ.f (K.neg a))) (L.neg (φ.f a)) := by
        generalize φ.f a = u; generalize φ.f (K.neg a) = v; lib_ring
    _ = L.neg (φ.f a) := by rw [e]; generalize φ.f a = u; lib_ring

theorem hm_intK : ∀ c, φ.f (intK K c) = intK L c
  | Int.ofNat n => hm_natK K φ n
  | Int.negSucc n => (hm_neg K φ _).trans (congrArg L.neg (hm_natK K φ (n + 1)))

theorem hm_powK (a : R) : ∀ e, φ.f (powK K a e) = powK L (φ.f a) e
  | 0 => φ.one
  | e + 1 => by show φ.f (K.mul _ a) = L.mul _ _; rw [φ.mul, hm_powK a e]

theorem hm_monK (x : Nat → R) : ∀ (m : MonW) k, φ.f (monK K x m k) = monK L (fun j => φ.f (x j)) m k
  | [], _ => φ.one
  | e :: es, k => by show φ.f (K.mul _ _) = L.mul _ _; rw [φ.mul, hm_powK K φ, hm_monK x es (k + 1)]

/-- **A ring homomorphism commutes with evaluation.** -/
theorem hm_evalW (x : Nat → R) : ∀ f : PolW, φ.f (evalW K x f) = evalW L (fun j => φ.f (x j)) f
  | [] => φ.zero
  | t :: l => by
    show φ.f (K.add (K.mul _ _) _) = L.add (L.mul _ _) _
    rw [φ.add, φ.mul, hm_intK K φ, hm_monK K φ, hm_evalW x l]

end

/-- **inter respects agreement below n + 1.** -/
theorem inter_agree {R S : Type} (g : R → S) (a b : Nat → R) (a' b' : Nat → S) (n : Nat)
    (ha : ∀ i, i < n + 1 → g (a i) = a' i) (hb : ∀ i, i < n + 1 → g (b i) = b' i) :
    ∀ j, j < 2 * (n + 1) → g (inter a b j) = inter a' b' j := fun j hj => by
  show g (if j % 2 == 0 then a (j / 2) else b (j / 2)) = (if j % 2 == 0 then a' (j / 2) else b' (j / 2))
  cases (j % 2 == 0) with
  | true => exact ha _ (half_lt j n hj)
  | false => exact hb _ (half_lt j n hj)

end LibPolWSupp

#print axioms LibPolWSupp.inter
#print axioms LibPolWSupp.xW
#print axioms LibPolWSupp.yW
#print axioms LibPolWSupp.two_pos
#print axioms LibPolWSupp.mod_even
#print axioms LibPolWSupp.div_even
#print axioms LibPolWSupp.mod_odd
#print axioms LibPolWSupp.div_odd
#print axioms LibPolWSupp.inter_even
#print axioms LibPolWSupp.inter_odd
#print axioms LibPolWSupp.half_lt
#print axioms LibPolWSupp.suppOK
#print axioms LibPolWSupp.suppOK_head
#print axioms LibPolWSupp.suppOK_tail
#print axioms LibPolWSupp.eval_xW
#print axioms LibPolWSupp.eval_yW
#print axioms LibPolWSupp.monK_agree
#print axioms LibPolWSupp.eval_supp
#print axioms LibPolWSupp.hm_natK
#print axioms LibPolWSupp.hm_neg
#print axioms LibPolWSupp.hm_intK
#print axioms LibPolWSupp.hm_powK
#print axioms LibPolWSupp.hm_monK
#print axioms LibPolWSupp.hm_evalW
#print axioms LibPolWSupp.inter_agree
