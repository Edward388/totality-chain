/-
  lib/ASTrace.lean — T46 shared library (G1597d): the trace c ↦ c + c^p + … + c^(p^(e−1)) is not identically zero
  on a finite field of p^e elements (e ≥ 1).

    frobP l        the coefficient list of l(x)^p when the coefficients are fixed by x ↦ x^p (spread by p)
    trP e          trace polynomial: trP 0 = [], trP (e+1) = x + (trP e)^p
    ev_trP         ev (trP e) c = trc c e
    len_trP        |trP e| ≤ p^e
    not_allZ_trP   the coefficient of x in trP (e+1) is 1
    trc_ex         duplicate-free list of p^e elements, no zero divisors ⇒ ∃ c, trc c e ≠ 0   (root count)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASFrob

namespace LibASTrace
open DetChain LibRing LibPoly LibASFrob

variable {R : Type} (K : CRing R) (p1 : Nat)

/-- every entry is fixed by x ↦ x^p -/
def AllFx : List R → Prop
  | [] => True
  | a :: l => pw K a (p1 + 1) = a ∧ AllFx l

def frobP : List R → List R
  | [] => []
  | a :: l => a :: (LibEulerCrit.zeros K p1 ++ frobP l)

def trP : Nat → List R
  | 0 => []
  | e + 1 => addP K [K.zero, K.one] (frobP K p1 (trP e))

theorem ev_zeros_app (x : R) (q : List R) : ∀ n, ev K (LibEulerCrit.zeros K n ++ q) x = K.mul (pw K x n) (ev K q x)
  | 0 => by show ev K q x = K.mul K.one (ev K q x); generalize ev K q x = a; lib_ring
  | n + 1 => by
    show K.add K.zero (K.mul x (ev K (LibEulerCrit.zeros K n ++ q) x)) = K.mul (K.mul (pw K x n) x) (ev K q x)
    rw [ev_zeros_app x q n]; generalize pw K x n = a; generalize ev K q x = b; lib_ring

theorem ev_frobP (hp : LibZp.Prime1 p1) (hch : castN K (p1 + 1) = K.zero) (x : R) :
    ∀ l : List R, AllFx K p1 l → pw K (ev K l x) (p1 + 1) = ev K (frobP K p1 l) x
  | [], _ => by
    show pw K K.zero (p1 + 1) = K.zero
    show K.mul (pw K K.zero p1) K.zero = K.zero; generalize pw K K.zero p1 = a; lib_ring
  | a :: l, h => by
    show pw K (K.add a (K.mul x (ev K l x))) (p1 + 1) = K.add a (K.mul x (ev K (LibEulerCrit.zeros K p1 ++ frobP K p1 l) x))
    rw [LibFrob.frob_add K p1 hp hch, LibEuler.mul_pw_r, h.1, ev_frobP hp hch x l h.2, ev_zeros_app]
    show K.add a (K.mul (K.mul (pw K x p1) x) _) = _
    generalize pw K x p1 = u; generalize ev K (frobP K p1 l) x = v; lib_ring

theorem allFx_zeros (hN : 1 ≤ p1) : ∀ n, AllFx K p1 (LibEulerCrit.zeros K n)
  | 0 => trivial
  | n + 1 => ⟨by
      obtain ⟨q, hq⟩ : ∃ q, p1 = q + 1 := match p1, hN with
        | q + 1, _ => ⟨q, rfl⟩
      rw [hq]; show K.mul (pw K K.zero (q + 1)) K.zero = K.zero; generalize pw K K.zero (q + 1) = a; lib_ring,
    allFx_zeros hN n⟩

theorem allFx_app : ∀ (l q : List R), AllFx K p1 l → AllFx K p1 q → AllFx K p1 (l ++ q)
  | [], _, _, hq => hq
  | _ :: l, q, hl, hq => ⟨hl.1, allFx_app l q hl.2 hq⟩

theorem allFx_frobP (hN : 1 ≤ p1) : ∀ l : List R, AllFx K p1 l → AllFx K p1 (frobP K p1 l)
  | [], _ => trivial
  | _ :: l, h => ⟨h.1, allFx_app K p1 _ _ (allFx_zeros K p1 hN p1) (allFx_frobP hN l h.2)⟩

theorem allFx_addP (hp : LibZp.Prime1 p1) (hch : castN K (p1 + 1) = K.zero) :
    ∀ l q : List R, AllFx K p1 l → AllFx K p1 q → AllFx K p1 (addP K l q)
  | [], _, _, hq => hq
  | _ :: _, [], hl, _ => hl
  | a :: l, b :: q, hl, hq => ⟨by rw [LibFrob.frob_add K p1 hp hch, hl.1, hq.1], allFx_addP hp hch l q hl.2 hq.2⟩

theorem allFx_trP (hp : LibZp.Prime1 p1) (hch : castN K (p1 + 1) = K.zero) (hN : 1 ≤ p1) :
    ∀ e, AllFx K p1 (trP K p1 e)
  | 0 => trivial
  | e + 1 => allFx_addP K p1 hp hch _ _
      ⟨show pw K K.zero (p1 + 1) = K.zero by
          show K.mul (pw K K.zero p1) K.zero = K.zero; generalize pw K K.zero p1 = a; lib_ring,
       show pw K K.one (p1 + 1) = K.one from LibFermat.pw_one K _, trivial⟩
      (allFx_frobP K p1 hN _ (allFx_trP hp hch hN e))

/-- **The trace polynomial.** -/
theorem ev_trP (hp : LibZp.Prime1 p1) (hch : castN K (p1 + 1) = K.zero) (hN : 1 ≤ p1) (c : R) :
    ∀ e, ev K (trP K p1 e) c = trc K p1 c e
  | 0 => rfl
  | e + 1 => by
    show ev K (addP K [K.zero, K.one] (frobP K p1 (trP K p1 e))) c = K.add c (pw K (trc K p1 c e) (p1 + 1))
    rw [ev_addP, ← ev_frobP K p1 hp hch c _ (allFx_trP K p1 hp hch hN e), ev_trP hp hch hN c e]
    show K.add (K.add K.zero (K.mul c (K.add K.one (K.mul c K.zero)))) _ = _
    generalize pw K (trc K p1 c e) (p1 + 1) = a; lib_ring

theorem len_zeros_app (q : List R) : ∀ n, (LibEulerCrit.zeros K n ++ q).length = n + q.length
  | 0 => (Nat.zero_add _).symm
  | n + 1 => by
    show (LibEulerCrit.zeros K n ++ q).length + 1 = n + 1 + q.length
    rw [len_zeros_app q n]; lib_nat

theorem len_frobP : ∀ l : List R, (frobP K p1 l).length = (p1 + 1) * l.length
  | [] => rfl
  | _ :: l => by
    show (LibEulerCrit.zeros K p1 ++ frobP K p1 l).length + 1 = (p1 + 1) * (l.length + 1)
    rw [len_zeros_app, len_frobP l]; lib_nat

theorem len_addP_le : ∀ (l q : List R) (n : Nat), l.length ≤ n → q.length ≤ n → (addP K l q).length ≤ n
  | [], _, _, _, hq => hq
  | _ :: _, [], _, hl, _ => hl
  | _ :: l, _ :: q, n, hl, hq => by
    cases n with
    | zero => exact absurd hl (Nat.not_succ_le_zero _)
    | succ n =>
      show (addP K l q).length + 1 ≤ n + 1
      exact Nat.succ_le_succ (len_addP_le l q n (Nat.le_of_succ_le_succ hl) (Nat.le_of_succ_le_succ hq))

theorem two_le_pow (hN : 1 ≤ p1) : ∀ e, 2 ≤ (p1 + 1) ^ (e + 1)
  | 0 => by show 2 ≤ 1 * (p1 + 1); rw [Nat.one_mul]; exact Nat.succ_le_succ hN
  | e + 1 => by
    show 2 ≤ (p1 + 1) ^ (e + 1) * (p1 + 1)
    exact Nat.le_trans (two_le_pow hN e) (Nat.le_mul_of_pos_right _ (Nat.succ_pos p1))

theorem len_trP (hN : 1 ≤ p1) : ∀ e, (trP K p1 e).length ≤ (p1 + 1) ^ e
  | 0 => Nat.zero_le _
  | e + 1 => len_addP_le K _ _ _ (two_le_pow p1 hN e)
      (by
        rw [len_frobP]
        show (p1 + 1) * (trP K p1 e).length ≤ (p1 + 1) ^ e * (p1 + 1)
        rw [Nat.mul_comm (p1 + 1)]; exact Nat.mul_le_mul_right _ (len_trP hN e))

theorem not_allZ_trP (h10 : K.one ≠ K.zero) (hN : 1 ≤ p1) (e : Nat) : ¬ AllZ K (trP K p1 (e + 1)) := by
  obtain ⟨q, hq⟩ : ∃ q, p1 = q + 1 := match p1, hN with
    | q + 1, _ => ⟨q, rfl⟩
  intro hz
  cases hP : trP K p1 e with
  | nil =>
    have h2 : AllZ K (addP K [K.zero, K.one] (frobP K p1 (trP K p1 e))) := hz
    rw [hP] at h2
    exact h10 h2.2.1
  | cons a l =>
    have h2 : AllZ K (addP K [K.zero, K.one] (frobP K p1 (trP K p1 e))) := hz
    rw [hP] at h2
    have h3 : AllZ K (K.add K.zero a :: K.add K.one K.zero :: addP K [] (LibEulerCrit.zeros K q ++ frobP K p1 l)) := by
      have e3 : frobP K p1 (a :: l) = a :: K.zero :: (LibEulerCrit.zeros K q ++ frobP K p1 l) := by
        show a :: (LibEulerCrit.zeros K p1 ++ frobP K p1 l) = _
        rw [hq]; rfl
      rw [e3] at h2; exact h2
    apply h10
    rw [show K.one = K.add K.one K.zero by lib_ring]; exact h3.2.1

/-- decidable search for a witness -/
theorem find_ne (d : DecidableEq R) (T : R → R) :
    ∀ l : List R, (∃ c, T c ≠ K.zero) ∨ (∀ c, c ∈ l → T c = K.zero)
  | [] => Or.inr (fun _ h => nomatch h)
  | a :: l => by
    cases d (T a) K.zero with
    | isFalse h => exact Or.inl ⟨a, h⟩
    | isTrue h =>
      cases find_ne d T l with
      | inl hx => exact Or.inl hx
      | inr hall =>
        refine Or.inr (fun c hc => ?_)
        cases hc with
        | head => exact h
        | tail _ h' => exact hall c h'

/-- **The trace is not identically zero.** -/
theorem trc_ex (d : DecidableEq R) (hK : NoZD K) (h10 : K.one ≠ K.zero) (hp : LibZp.Prime1 p1)
    (hch : castN K (p1 + 1) = K.zero) (hN : 1 ≤ p1) (els : List R) (hd : Dist els)
    (e : Nat) (hlen : els.length = (p1 + 1) ^ (e + 1)) : ∃ c, trc K p1 c (e + 1) ≠ K.zero := by
  cases find_ne K d (fun c => trc K p1 c (e + 1)) els with
  | inl h => exact h
  | inr hall =>
    exact absurd (allZ_of_roots K hK els (trP K p1 (e + 1)) hd (by rw [hlen]; exact len_trP K p1 hN (e + 1))
      (fun x hx => by rw [ev_trP K p1 hp hch hN x (e + 1)]; exact hall x hx)) (not_allZ_trP K p1 h10 hN e)

end LibASTrace

#print axioms LibASTrace.ev_trP
#print axioms LibASTrace.len_trP
#print axioms LibASTrace.not_allZ_trP
#print axioms LibASTrace.trc_ex

#print axioms LibASTrace.ev_zeros_app
#print axioms LibASTrace.ev_frobP
#print axioms LibASTrace.allFx_zeros
#print axioms LibASTrace.allFx_app
#print axioms LibASTrace.allFx_frobP
#print axioms LibASTrace.allFx_addP
#print axioms LibASTrace.allFx_trP
#print axioms LibASTrace.len_zeros_app
#print axioms LibASTrace.len_frobP
#print axioms LibASTrace.len_addP_le
#print axioms LibASTrace.two_le_pow
#print axioms LibASTrace.find_ne
