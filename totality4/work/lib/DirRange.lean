/-
  lib/DirRange.lean — T46 shared library, cycle 837 (G838a): Dirichlet convolution as a double sum over a fixed range.

    rg N            [1, 2, …, N];  mem_rg (1 ≤ x ≤ N)
    ind b x         cond b x 0
    coll_one        1 ≤ t ≤ N ⇒ Σ_{d ≤ N} [d = t] G(d) = G(t);  coll_zero (t > N ⇒ 0)
    pad             F = 0 for x > n ⇒ Σ_{rg (n+j)} F = Σ_{rg n} F
    upto_rg         Σ_{divsUpTo n k} F = Σ_{a ≤ k} [a ∣ n] F(a)
    inner_coll      1 ≤ a ⇒ Σ_{b ≤ n} [ab = n] H(b) = [a ∣ n] H(n/a)
    dconv_D2        (f ⋆ g)(n) = Σ_{a ≤ N} Σ_{b ≤ N} [ab = n] f(a)g(b)   (0 < n ≤ N)
  Lean 4 core only, no axioms.
-/
import lib.DirUnitL

namespace LibDirRange
open DetChain LibRing LibSum LibDirConv

variable {R : Type} (K : CRing R)

def rg : Nat → List Nat
  | 0 => []
  | k + 1 => rg k ++ [k + 1]

def ind (b : Bool) (x : R) : R := cond b x K.zero

theorem mem_app {x : Nat} : ∀ {l m : List Nat}, x ∈ l ++ m → x ∈ l ∨ x ∈ m
  | [], _, h => Or.inr h
  | _ :: _, _, .head _ => Or.inl (.head _)
  | _ :: l, _, .tail _ h => match mem_app (l := l) h with
    | Or.inl h' => Or.inl (.tail _ h')
    | Or.inr h' => Or.inr h'

theorem mem_rg {x : Nat} : ∀ {N}, x ∈ rg N → 1 ≤ x ∧ x ≤ N
  | 0, h => nomatch h
  | N + 1, h => by
    cases mem_app h with
    | inl h' => have ⟨a, b⟩ := mem_rg h'; exact ⟨a, Nat.le_succ_of_le b⟩
    | inr h' =>
      cases h' with
      | head => exact ⟨Nat.succ_le_succ (Nat.zero_le N), Nat.le_refl _⟩
      | tail _ h'' => nomatch h''

theorem beq_false_of_ne {x y : Nat} (h : x ≠ y) : Nat.beq x y = false := by
  cases hb : Nat.beq x y with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem beq_true_of_eq {x y : Nat} (h : x = y) : Nat.beq x y = true := by
  rw [h]; exact LibMod.beq_self y

theorem az (a : R) : K.add a (K.add K.zero K.zero) = a := by lib_ring
theorem za (a : R) : K.add K.zero (K.add a K.zero) = a := by lib_ring

theorem coll_zero (G : Nat → R) (t : Nat) : ∀ N, N < t → sum (toSemi K) (fun d => ind K (Nat.beq d t) (G d)) (rg N) = K.zero
  | 0, _ => rfl
  | N + 1, h => by
    show sum (toSemi K) _ (rg N ++ [N + 1]) = _
    rw [sum_append, coll_zero G t N (Nat.lt_of_succ_lt h)]
    show K.add K.zero (K.add (ind K (Nat.beq (N + 1) t) (G (N + 1))) K.zero) = K.zero
    rw [beq_false_of_ne (Nat.ne_of_lt h)]
    exact az K K.zero

theorem coll_one (G : Nat → R) (t : Nat) (ht : 1 ≤ t) : ∀ N, t ≤ N → sum (toSemi K) (fun d => ind K (Nat.beq d t) (G d)) (rg N) = G t
  | 0, h => absurd (Nat.lt_of_lt_of_le ht h) (Nat.lt_irrefl 0)
  | N + 1, h => by
    show sum (toSemi K) _ (rg N ++ [N + 1]) = _
    rw [sum_append]
    cases Nat.lt_or_ge t (N + 1) with
    | inl hl =>
      rw [coll_one G t ht N (Nat.le_of_lt_succ hl)]
      show K.add (G t) (K.add (ind K (Nat.beq (N + 1) t) (G (N + 1))) K.zero) = G t
      rw [beq_false_of_ne (fun e => Nat.lt_irrefl t (by rw [e] at hl; exact hl))]
      exact az K (G t)
    | inr hg =>
      have e : t = N + 1 := Nat.le_antisymm h hg
      rw [e, coll_zero K G (N + 1) N (Nat.lt_succ_self N)]
      show K.add K.zero (K.add (ind K (Nat.beq (N + 1) (N + 1)) (G (N + 1))) K.zero) = G (N + 1)
      rw [beq_true_of_eq rfl]
      exact za K _

theorem pad (F : Nat → R) (n : Nat) (hF : ∀ x, n < x → F x = K.zero) :
    ∀ j, sum (toSemi K) F (rg (n + j)) = sum (toSemi K) F (rg n)
  | 0 => rfl
  | j + 1 => by
    show sum (toSemi K) F (rg (n + j) ++ [n + j + 1]) = _
    rw [sum_append, pad F n hF j]
    show K.add (sum (toSemi K) F (rg n)) (K.add (F (n + j + 1)) K.zero) = _
    rw [hF (n + j + 1) (Nat.lt_succ_of_le (Nat.le_add_right n j))]
    exact az K _

theorem upto_rg (F : Nat → R) (n : Nat) : ∀ k,
    sum (toSemi K) F (LibDivs.divsUpTo n k) = sum (toSemi K) (fun a => ind K (Nat.beq (LibVal.qr a n).2 0) (F a)) (rg k)
  | 0 => rfl
  | k + 1 => by
    show sum (toSemi K) F (LibDivs.divsUpTo n k ++ cond (Nat.beq (LibVal.qr (k + 1) n).2 0) [k + 1] [])
      = sum (toSemi K) _ (rg k ++ [k + 1])
    rw [sum_append, sum_append, upto_rg F n k]
    show K.add (sum (toSemi K) (fun a => ind K (Nat.beq (LibVal.qr a n).2 0) (F a)) (rg k))
        (sum (toSemi K) F (cond (Nat.beq (LibVal.qr (k + 1) n).2 0) [k + 1] []))
      = K.add (sum (toSemi K) (fun a => ind K (Nat.beq (LibVal.qr a n).2 0) (F a)) (rg k))
        (K.add (ind K (Nat.beq (LibVal.qr (k + 1) n).2 0) (F (k + 1))) K.zero)
    generalize sum (toSemi K) (fun a => ind K (Nat.beq (LibVal.qr a n).2 0) (F a)) (rg k) = S
    generalize Nat.beq (LibVal.qr (k + 1) n).2 0 = B
    cases B with
    | false => show K.add S K.zero = K.add S (K.add K.zero K.zero); lib_ring
    | true => rfl

/-- x > n > 0 ⇒ xy ≠ n. -/
theorem mul_ne {n x : Nat} (hn : 0 < n) (hx : n < x) : ∀ y, x * y ≠ n
  | 0, e => Nat.lt_irrefl 0 (by rw [show x * 0 = 0 from rfl] at e; rw [← e] at hn; exact hn)
  | y + 1, e => by
    have : x ≤ x * (y + 1) := Nat.le_add_left x (x * y)
    rw [e] at this; exact Nat.lt_irrefl n (Nat.lt_of_lt_of_le hx this)

theorem mul_ne' {n x : Nat} (hn : 0 < n) (hx : n < x) (y : Nat) : y * x ≠ n := by
  rw [Nat.mul_comm]; exact mul_ne hn hx y

/-- **Collapse of the inner sum.** -/
theorem inner_coll (H : Nat → R) {a n : Nat} (ha : 1 ≤ a) (hn : 0 < n) :
    sum (toSemi K) (fun b => ind K (Nat.beq (a * b) n) (H b)) (rg n) = ind K (Nat.beq (LibVal.qr a n).2 0) (H (LibDivSum.cof n a)) := by
  have hq := LibVal.qr_spec ha n
  rw [hq.2]
  have hs := LibMod.spec a n
  cases hm : LibMod.md a n with
  | zero =>
    have hc : a * LibDivSum.cof n a = n := by
      show a * (LibVal.qr a n).1 = n; rw [hq.1]; rw [hm] at hs; exact hs.symm
    have hpt : ∀ b, ind K (Nat.beq (a * b) n) (H b) = ind K (Nat.beq b (LibDivSum.cof n a)) (H b) := fun b => by
      cases hb : Nat.beq b (LibDivSum.cof n a) with
      | true => rw [beq_true_of_eq ((congrArg (a * ·) (Nat.eq_of_beq_eq_true hb)).trans hc)]
      | false =>
        rw [beq_false_of_ne (fun e => Nat.ne_of_beq_eq_false hb (Nat.eq_of_mul_eq_mul_left ha (e.trans hc.symm)))]
    rw [sum_ext (toSemi K) _ _ hpt]
    have c1 : 1 ≤ LibDivSum.cof n a := by
      cases h0 : LibDivSum.cof n a with
      | zero => rw [h0] at hc; rw [show a * 0 = 0 from rfl] at hc; rw [← hc] at hn; exact absurd hn (Nat.lt_irrefl 0)
      | succ c => exact Nat.succ_le_succ (Nat.zero_le c)
    have c2 : LibDivSum.cof n a ≤ n := by
      cases a with
      | zero => exact absurd ha (Nat.lt_irrefl 0)
      | succ a' =>
        exact Nat.le_trans (Nat.le_add_left (LibDivSum.cof n (a' + 1)) (a' * LibDivSum.cof n (a' + 1)))
          (Nat.le_of_eq ((Nat.succ_mul a' _).symm.trans hc))
    exact coll_one K H _ c1 n c2
  | succ r =>
    refine (sum_ext (toSemi K) _ (fun _ => K.zero) (fun b => ?_) _).trans (sum_zero (toSemi K) _)
    rw [beq_false_of_ne (fun e => by
      have := LibMod.md_zero_of_dvd ha (⟨b, e.symm⟩ : a ∣ n)
      rw [hm] at this; exact Nat.noConfusion this)]
    rfl

/-- **(f ⋆ g)(n) = Σ_{a,b ≤ n} [ab = n] f(a)g(b).** -/
theorem dconv_D2n (f g : Nat → R) (n : Nat) (hn : 0 < n) :
    dconv K f g n = sum (toSemi K) (fun a => sum (toSemi K) (fun b => ind K (Nat.beq (a * b) n) (K.mul (f a) (g b))) (rg n)) (rg n) := by
  show sum (toSemi K) _ (LibDivs.divsUpTo n n) = _
  rw [upto_rg]
  apply sum_ext_mem (toSemi K); intro a ha
  exact (inner_coll K (fun b => K.mul (f a) (g b)) (mem_rg ha).1 hn).symm

/-- **Enlarging the range changes nothing: N = n + j.** -/
theorem dconv_D2 (f g : Nat → R) (n : Nat) (hn : 0 < n) (j : Nat) :
    dconv K f g n = sum (toSemi K) (fun a => sum (toSemi K) (fun b => ind K (Nat.beq (a * b) n) (K.mul (f a) (g b))) (rg (n + j))) (rg (n + j)) := by
  rw [dconv_D2n K f g n hn]
  have hin : ∀ a, sum (toSemi K) (fun b => ind K (Nat.beq (a * b) n) (K.mul (f a) (g b))) (rg (n + j))
      = sum (toSemi K) (fun b => ind K (Nat.beq (a * b) n) (K.mul (f a) (g b))) (rg n) := fun a =>
    pad K _ n (fun b hb => by show ind K (Nat.beq (a * b) n) _ = K.zero; rw [beq_false_of_ne (mul_ne' hn hb a)]; rfl) j
  rw [sum_ext (toSemi K) _ _ hin]
  exact (pad K _ n (fun a ha => by
    refine (sum_ext (toSemi K) _ (fun _ => K.zero) (fun b => ?_) _).trans (sum_zero (toSemi K) _)
    show ind K (Nat.beq (a * b) n) _ = K.zero; rw [beq_false_of_ne (mul_ne hn ha b)]; rfl) j).symm

end LibDirRange

#print axioms LibDirRange.coll_one
#print axioms LibDirRange.inner_coll
#print axioms LibDirRange.dconv_D2

#print axioms LibDirRange.mem_app
#print axioms LibDirRange.mem_rg
#print axioms LibDirRange.beq_false_of_ne
#print axioms LibDirRange.beq_true_of_eq
#print axioms LibDirRange.az
#print axioms LibDirRange.za
#print axioms LibDirRange.coll_zero
#print axioms LibDirRange.pad
#print axioms LibDirRange.upto_rg
#print axioms LibDirRange.mul_ne
#print axioms LibDirRange.mul_ne'
#print axioms LibDirRange.dconv_D2n
