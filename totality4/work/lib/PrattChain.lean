/-
  lib/PrattChain.lean — T46 shared library, cycle 131: chained Pratt certificates (factors may be primes certified earlier).

    memB, memB_spec      Bool membership
    chkQ done q          trial division if q ≤ 10⁶, otherwise q must be in the previously certified list done
    certL L done         checks (k, a, G) in order, adding k + 1 to done
    certL_sound          if done consists of primes and certL L done = true then every k + 1 in L is prime
    Test: decide 1000000007 (certifying 500000003 first)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Pratt

namespace LibPrattChain
open LibMod LibOrd LibFPM LibPratt LibPratt2 LibPrimeTest LibPrattC LibPrimePow

def memB (q : Nat) : List Nat → Bool
  | [] => false
  | x :: l => cond (Nat.beq q x) true (memB q l)

theorem memB_spec {q : Nat} : ∀ {l : List Nat}, memB q l = true → q ∈ l
  | [], h => Bool.noConfusion h
  | x :: l, h => by
    unfold memB at h
    cases hb : Nat.beq q x
    · rw [hb] at h; exact List.Mem.tail x (memB_spec h)
    · rw [LibMod.beq_true hb]; exact List.Mem.head _

def chkQ (done : List Nat) (q : Nat) : Bool := cond (Nat.ble q 1000000) (isPrimeB q) (memB q done)

theorem chkQ_spec {done : List Nat} (hd : ∀ x, x ∈ done → Prime x) {q : Nat} (h : chkQ done q = true) : Prime q := by
  unfold chkQ at h
  cases hb : Nat.ble q 1000000
  · rw [hb] at h; exact hd q (memB_spec h)
  · rw [hb] at h; exact ⟨two_le_of_isPrimeB h, isPrimeB_sound h⟩

def chk' (done : List Nat) (a k : Nat) : List Nat → Bool
  | [] => true
  | q :: G => cond (chkQ done q) (cond (Nat.beq (q * (k / q)) k)
      (cond (Nat.beq (pm a (k / q) (k + 1)) 1) false (chk' done a k G)) false) false

theorem chk'_spec (done : List Nat) (a k : Nat) : ∀ G, chk' done a k G = true → ∀ q, q ∈ G →
    chkQ done q = true ∧ q * (k / q) = k ∧ pm a (k / q) (k + 1) ≠ 1
  | [], _, _, hq => nomatch hq
  | g :: G, h, q, hq => by
    unfold chk' at h
    cases h1 : chkQ done g
    · rw [h1] at h; exact Bool.noConfusion h
    · rw [h1] at h
      cases h2 : Nat.beq (g * (k / g)) k
      · rw [h2] at h; exact Bool.noConfusion h
      · rw [h2] at h
        cases h3 : Nat.beq (pm a (k / g) (k + 1)) 1
        · rw [h3] at h
          cases hq with
          | head => exact ⟨h1, LibMod.beq_true h2, fun e => by rw [e, LibMod.beq_self] at h3; exact Bool.noConfusion h3⟩
          | tail _ hq' => exact chk'_spec done a k G h q hq'
        · rw [h3] at h; exact Bool.noConfusion h

def one (done : List Nat) (a k : Nat) (G : List Nat) : Bool :=
  cond (Nat.ble 1 k) (cond (Nat.beq (prodL G) k) (cond (Nat.beq (pm a k (k + 1)) 1) (chk' done a k G) false) false) false

theorem one_sound {done : List Nat} (hd : ∀ x, x ∈ done → Prime x) {a k : Nat} {G : List Nat}
    (h : one done a k G = true) : Prime (k + 1) := by
  unfold one at h
  cases h1 : Nat.ble 1 k
  · rw [h1] at h; exact Bool.noConfusion h
  · rw [h1] at h
    have hk : 1 ≤ k := Nat.le_of_ble_eq_true h1
    cases h2 : Nat.beq (prodL G) k
    · rw [h2] at h; exact Bool.noConfusion h
    · rw [h2] at h
      cases h3 : Nat.beq (pm a k (k + 1)) 1
      · rw [h3] at h; exact Bool.noConfusion h
      · rw [h3] at h
        have hc := chk'_spec done a k G h
        have ho : IsOrd (LibSum.toSemi (znR k)) (mk k a) k := by
          apply ord_exact (LibSum.toSemi (znR k)) (mk k a) k hk
          · rw [pw_ZN]; exact to_pw hk (LibMod.beq_true h3)
          · intro g hg; exact chkQ_spec hd (hc g hg).1
          · exact LibMod.beq_true h2
          · intro q hq
            obtain ⟨_, e2, e3⟩ := hc q hq
            exact ⟨k / q, e2, fun e => e3 (of_pw hk (by rw [← pw_ZN]; exact e))⟩
        exact ⟨Nat.succ_le_succ hk, prime_of_ord k (mk k a) ho hk⟩

def certL : List (Nat × Nat × List Nat) → List Nat → Bool
  | [], _ => true
  | (k, a, G) :: L, done => cond (one done a k G) (certL L ((k + 1) :: done)) false

/-- **Soundness of chained certificates.** -/
theorem certL_sound : ∀ (L : List (Nat × Nat × List Nat)) (done : List Nat), (∀ x, x ∈ done → Prime x) →
    certL L done = true → ∀ e, e ∈ L → Prime (e.1 + 1)
  | [], _, _, _, _, he => nomatch he
  | (k, a, G) :: L, done, hd, h, e, he => by
    unfold certL at h
    cases h1 : one done a k G
    · rw [h1] at h; exact Bool.noConfusion h
    · rw [h1] at h
      have pk := one_sound hd h1
      have hd' : ∀ x, x ∈ (k + 1) :: done → Prime x := by
        intro x hx
        cases hx with
        | head => exact pk
        | tail _ hx' => exact hd x hx'
      cases he with
      | head => exact pk
      | tail _ he' => exact certL_sound L ((k + 1) :: done) hd' h e he'

set_option maxRecDepth 20000 in
theorem prime_1000000007 : Prime 1000000007 :=
  certL_sound [(500000002, 2, [2, 41, 41, 148721]), (1000000006, 5, [2, 500000003])] [] (fun _ h => nomatch h)
    (by decide) (1000000006, 5, [2, 500000003]) (List.Mem.tail _ (List.Mem.head _))

end LibPrattChain

#print axioms LibPrattChain.certL_sound
#print axioms LibPrattChain.prime_1000000007

#print axioms LibPrattChain.memB_spec
#print axioms LibPrattChain.chkQ_spec
#print axioms LibPrattChain.chk'_spec
#print axioms LibPrattChain.one_sound
