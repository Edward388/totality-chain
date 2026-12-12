/-
  lang/MultExt — T51 / G4 (b1) at all n, glue for σ = R * C: **two multiplicative functions that agree at 1 and on every
  prime power agree at every n ≥ 1** (descent on the least prime factor, as lang/Val.dv_of_local):
    ndv_ppow   q ≠ p primes ⇒ q ∤ p^v
    cop_ppow   p prime, p ∤ m ⇒ p^v and m are coprime (in the sense of lang/DivSplit.Cop)
    mult_ext   Mult f, Mult g, f 1 = g 1, f(p^v) = g(p^v) for all primes p ⇒ f n = g n for n ≥ 1
  n = p^v · m with p the least prime factor and p ∤ m (lang/Val.split), v ≥ 1, m < n.
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import lang.Val
import lang.ConvMult

namespace MultExt

open FTAChain DivSplit ConvMult

local notation "Z" => LibInt.intR

theorem mul_pos1 : ∀ a b : Nat, 1 ≤ a → 1 ≤ b → 1 ≤ a * b
  | 0, _, ha, _ => absurd ha (Nat.not_succ_le_zero 0)
  | _ + 1, 0, _, hb => absurd hb (Nat.not_succ_le_zero 0)
  | a' + 1, b' + 1, _, _ => Nat.le_trans (Nat.le_add_left 1 a') (Nat.le_add_left (a' + 1) ((a' + 1) * b'))

theorem pow_pos (l : Nat) : ∀ v, 1 ≤ (l + 1 + 1) ^ v
  | 0 => Nat.le_refl 1
  | v + 1 => mul_pos1 _ _ (pow_pos l v) (Nat.le_add_left 1 (l + 1))

theorem le_mul : ∀ a m : Nat, 1 ≤ a → m ≤ a * m
  | 0, _, ha => absurd ha (Nat.not_succ_le_zero 0)
  | a' + 1, m, _ => by
    rw [nsucc_mul]
    exact Nat.le_add_left m (a' * m)

theorem ndv_ppow (q l : Nat) (hq : ∀ e, Dv e (q + 1 + 1) → e = 1 ∨ e = q + 1 + 1)
    (hp : ∀ e, Dv e (l + 1 + 1) → e = 1 ∨ e = l + 1 + 1) (ne : ¬ q = l) :
    ∀ v, Dv (q + 1 + 1) ((l + 1 + 1) ^ v) → False
  | 0, h => dv_one_absurd q h
  | v + 1, h => by
    have hqp : Dv (q + 1 + 1) (l + 1 + 1) → False := fun hd => by
      rcases hp _ hd with e1 | e1
      · exact Nat.noConfusion (Nat.succ.inj e1)
      · exact ne (Nat.succ.inj (Nat.succ.inj e1))
    exact Val.ndv_mul q ((l + 1 + 1) ^ v) (l + 1 + 1) hq (ndv_ppow q l hq hp ne v) hqp h

theorem cop_ppow (l v m : Nat) (hp : ∀ e, Dv e (l + 1 + 1) → e = 1 ∨ e = l + 1 + 1)
    (hm : Dv (l + 1 + 1) m → False) : Cop ((l + 1 + 1) ^ v) m := fun d hd1 hd2 => by
  obtain ⟨c1, e1⟩ := hd1
  obtain ⟨c2, e2⟩ := hd2
  match d, e1, e2 with
  | 0, _, e2 => exact (hm ⟨0, by rw [e2]; lib_nat⟩).elim
  | 1, _, _ => rfl
  | i + 1 + 1, e1, e2 =>
    obtain ⟨q, hq, hqmin⟩ := lp_exists i
    have hqpr := lp_prime _ q hq hqmin
    have hqm : Dv (q + 1 + 1) m := dv_trans _ _ _ hq ⟨c2, by rw [e2]; lib_nat⟩
    have hqp : Dv (q + 1 + 1) ((l + 1 + 1) ^ v) := dv_trans _ _ _ hq ⟨c1, by rw [e1]; lib_nat⟩
    cases Nat.decEq q l with
    | isTrue e =>
      rw [e] at hqm
      exact (hm hqm).elim
    | isFalse e => exact (ndv_ppow q l hqpr hp e v hqp).elim

theorem mult_ext (f g : Nat → Int) (hf : Mult f) (hg : Mult g) (h1 : f 1 = g 1)
    (hpp : ∀ l v, (∀ e, Dv e (l + 1 + 1) → e = 1 ∨ e = l + 1 + 1) → f ((l + 1 + 1) ^ v) = g ((l + 1 + 1) ^ v)) :
    ∀ fuel n, n ≤ fuel → 1 ≤ n → f n = g n
  | 0, _, h, hn => absurd (Nat.le_trans hn h) (Nat.not_succ_le_zero 0)
  | fuel + 1, n, h, hn => by
    match n, h, hn with
    | 0, _, hn => exact absurd hn (Nat.not_succ_le_zero 0)
    | 1, _, _ => exact h1
    | i + 1 + 1, h, _ =>
      obtain ⟨l, hl, hmin⟩ := lp_exists i
      have hpr := lp_prime _ l hl hmin
      obtain ⟨v, m, hvm, hm⟩ := Val.split l (i + 1 + 1) (i + 1 + 1) (Nat.le_refl _) (Nat.le_add_left 1 (i + 1))
      have hm1 : 1 ≤ m := by
        cases m with
        | zero => exact (hm ⟨0, by lib_nat⟩).elim
        | succ k => exact Nat.le_add_left 1 k
      cases v with
      | zero =>
        have e : i + 1 + 1 = m := hvm.trans (by show 1 * m = m; lib_nat)
        exact (hm (e ▸ hl)).elim
      | succ v =>
        have hX : m ≤ (l + 1 + 1) ^ v * m := le_mul _ m (pow_pos l v)
        have hX1 : 1 ≤ (l + 1 + 1) ^ v * m := Nat.le_trans hm1 hX
        have en : i + 1 + 1 = (l + 1 + 1) ^ v * m * (l + 1 + 1) := by
          rw [hvm]
          show (l + 1 + 1) ^ v * (l + 1 + 1) * m = _
          lib_nat
        have hlt : m + 1 ≤ i + 1 + 1 :=
          Nat.le_trans (Nat.succ_le_succ hX) (Nat.le_trans (Val.lt_mul2 _ l hX1) (Nat.le_of_eq en.symm))
        have hmf : m ≤ fuel := Nat.le_of_succ_le_succ (Nat.le_trans hlt h)
        have hcop := cop_ppow l (v + 1) m hpr hm
        have hpos : 0 < (l + 1 + 1) ^ (v + 1) := pow_pos l (v + 1)
        rw [hvm, hf _ _ hpos hm1 hcop, hg _ _ hpos hm1 hcop, hpp l (v + 1) hpr,
          mult_ext f g hf hg h1 hpp fuel m hmf hm1]

end MultExt

#print axioms MultExt.mul_pos1
#print axioms MultExt.pow_pos
#print axioms MultExt.le_mul
#print axioms MultExt.ndv_ppow
#print axioms MultExt.cop_ppow
#print axioms MultExt.mult_ext
