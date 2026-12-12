/-
  lang/IdemAtom1 — T49 (Kummer step, abstract): **iterates of a ring endomorphism and a greedy atom for an orbit of
  idempotents**. E a commutative ring with decidable equality, φ : E → E additive, multiplicative, φ(1) = 1.
    it, it_comp                φ^k, φ^(b+a) = φ^a ∘ φ^b
    phi_zero, it_add, it_mul, it_one, it_zero, it_neg, it_idem
    gr, gr_spec                u_0 = 1, u_(k+1) = u_k φ^k(e) if that is nonzero, else u_k (1 − φ^k(e)); every u_k is a
                               nonzero idempotent with u_k φ^i(e) ∈ {u_k, 0} for i < k
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import FiniteRecChain
import lib.RingTac

namespace IdemAtom1

open FTAChain DetChain FiniteRecChain

variable {S : Type} (E : CRing S) (phi : S → S)

structure Endo : Prop where
  hadd : ∀ a b, phi (E.add a b) = E.add (phi a) (phi b)
  hmul : ∀ a b, phi (E.mul a b) = E.mul (phi a) (phi b)
  hone : phi E.one = E.one

def it : Nat → S → S
  | 0, a => a
  | k + 1, a => phi (it k a)

theorem it_comp (b : Nat) (x : S) : ∀ a, it phi (b + a) x = it phi a (it phi b x)
  | 0 => rfl
  | a + 1 => by
    show phi (it phi (b + a) x) = phi (it phi a (it phi b x))
    rw [it_comp b x a]

theorem phi_zero (H : Endo E phi) : phi E.zero = E.zero := by
  have h := H.hadd E.zero E.zero
  rw [E.zero_add] at h
  calc phi E.zero = E.add (E.add (phi E.zero) (phi E.zero)) (E.neg (phi E.zero)) := by lib_ring
    _ = E.add (phi E.zero) (E.neg (phi E.zero)) := by rw [← h]
    _ = E.zero := by lib_ring

theorem it_add (H : Endo E phi) (a b : S) : ∀ k, it phi k (E.add a b) = E.add (it phi k a) (it phi k b)
  | 0 => rfl
  | k + 1 => by
    show phi (it phi k (E.add a b)) = E.add (phi (it phi k a)) (phi (it phi k b))
    rw [it_add H a b k, H.hadd]

theorem it_mul (H : Endo E phi) (a b : S) : ∀ k, it phi k (E.mul a b) = E.mul (it phi k a) (it phi k b)
  | 0 => rfl
  | k + 1 => by
    show phi (it phi k (E.mul a b)) = E.mul (phi (it phi k a)) (phi (it phi k b))
    rw [it_mul H a b k, H.hmul]

theorem it_one (H : Endo E phi) : ∀ k, it phi k E.one = E.one
  | 0 => rfl
  | k + 1 => by
    show phi (it phi k E.one) = E.one
    rw [it_one H k, H.hone]

theorem it_zero (H : Endo E phi) : ∀ k, it phi k E.zero = E.zero
  | 0 => rfl
  | k + 1 => by
    show phi (it phi k E.zero) = E.zero
    rw [it_zero H k, phi_zero E phi H]

theorem it_neg (H : Endo E phi) (a : S) (k : Nat) : it phi k (E.neg a) = E.neg (it phi k a) := by
  have h : E.add (it phi k a) (it phi k (E.neg a)) = E.zero := by
    rw [← it_add E phi H, E.add_neg, it_zero E phi H]
  calc it phi k (E.neg a) = E.add (E.add (it phi k a) (it phi k (E.neg a))) (E.neg (it phi k a)) := by lib_ring
    _ = E.add E.zero (E.neg (it phi k a)) := by rw [h]
    _ = E.neg (it phi k a) := by lib_ring

theorem it_idem (H : Endo E phi) (g : S) (hg : E.mul g g = g) (k : Nat) :
    E.mul (it phi k g) (it phi k g) = it phi k g := by
  rw [← it_mul E phi H, hg]

variable [DecidableEq S]

/-- The greedy atom. -/
def gr (e : S) : Nat → S
  | 0 => E.one
  | k + 1 =>
    if E.mul (gr e k) (it phi k e) = E.zero then E.mul (gr e k) (E.add E.one (E.neg (it phi k e)))
    else E.mul (gr e k) (it phi k e)

def Spec (e : S) (k : Nat) : Prop :=
  gr E phi e k ≠ E.zero ∧ E.mul (gr E phi e k) (gr E phi e k) = gr E phi e k ∧
    ∀ i, i < k → (E.mul (gr E phi e k) (it phi i e) = gr E phi e k ∨ E.mul (gr E phi e k) (it phi i e) = E.zero)

theorem lt_succ_cases (i k : Nat) (h : i < k + 1) : i < k ∨ i = k :=
  match Nat.lt_or_ge i k with
  | Or.inl hl => Or.inl hl
  | Or.inr hg => Or.inr (Nat.le_antisymm (Nat.le_of_lt_succ h) hg)

/-- **Every u_k is a nonzero idempotent, an atom for φ^i(e), i < k.** -/
theorem gr_spec (H : Endo E phi) (h10 : E.one ≠ E.zero) (e : S) (he : E.mul e e = e) : ∀ k, Spec E phi e k
  | 0 => ⟨h10, E.one_mul E.one, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | k + 1 => by
    match gr_spec H h10 e he k with
    | ⟨hv0, hvv, hat⟩ =>
      have hff := it_idem E phi H e he k
      by_cases hvf : E.mul (gr E phi e k) (it phi k e) = E.zero
      · have hg : gr E phi e (k + 1) = E.mul (gr E phi e k) (E.add E.one (E.neg (it phi k e))) := ite_pos' _ _ hvf
        have hgv : gr E phi e (k + 1) = gr E phi e k := by
          rw [hg]
          calc E.mul (gr E phi e k) (E.add E.one (E.neg (it phi k e)))
              = E.add (gr E phi e k) (E.neg (E.mul (gr E phi e k) (it phi k e))) := by lib_ring
            _ = E.add (gr E phi e k) (E.neg E.zero) := by rw [hvf]
            _ = gr E phi e k := by lib_ring
        refine ⟨by rw [hgv]; exact hv0, by rw [hgv]; exact hvv, fun i hi => ?_⟩
        rw [hgv]
        match lt_succ_cases i k hi with
        | Or.inl hl => exact hat i hl
        | Or.inr he' => rw [he']; exact Or.inr hvf
      · have hg : gr E phi e (k + 1) = E.mul (gr E phi e k) (it phi k e) := ite_neg' _ _ hvf
        refine ⟨by rw [hg]; exact hvf, ?_, fun i hi => ?_⟩
        · rw [hg]
          calc E.mul (E.mul (gr E phi e k) (it phi k e)) (E.mul (gr E phi e k) (it phi k e))
              = E.mul (E.mul (gr E phi e k) (gr E phi e k)) (E.mul (it phi k e) (it phi k e)) := by lib_ring
            _ = E.mul (gr E phi e k) (it phi k e) := by rw [hvv, hff]
        · rw [hg]
          match lt_succ_cases i k hi with
          | Or.inl hl =>
            match hat i hl with
            | Or.inl h1 =>
              left
              calc E.mul (E.mul (gr E phi e k) (it phi k e)) (it phi i e)
                  = E.mul (E.mul (gr E phi e k) (it phi i e)) (it phi k e) := by lib_ring
                _ = E.mul (gr E phi e k) (it phi k e) := by rw [h1]
            | Or.inr h0 =>
              right
              calc E.mul (E.mul (gr E phi e k) (it phi k e)) (it phi i e)
                  = E.mul (E.mul (gr E phi e k) (it phi i e)) (it phi k e) := by lib_ring
                _ = E.mul E.zero (it phi k e) := by rw [h0]
                _ = E.zero := by lib_ring
          | Or.inr he' =>
            rw [he']
            left
            calc E.mul (E.mul (gr E phi e k) (it phi k e)) (it phi k e)
                = E.mul (gr E phi e k) (E.mul (it phi k e) (it phi k e)) := by lib_ring
              _ = E.mul (gr E phi e k) (it phi k e) := by rw [hff]

end IdemAtom1

#print axioms IdemAtom1.it
#print axioms IdemAtom1.it_comp
#print axioms IdemAtom1.phi_zero
#print axioms IdemAtom1.it_add
#print axioms IdemAtom1.it_mul
#print axioms IdemAtom1.it_one
#print axioms IdemAtom1.it_zero
#print axioms IdemAtom1.it_neg
#print axioms IdemAtom1.it_idem
#print axioms IdemAtom1.gr
#print axioms IdemAtom1.gr_spec
