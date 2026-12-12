/-
  lang/NthEis — T49 (general ℓ, Eisenstein's relation without p): the general form of Quint19.
  In a ring E of characteristic q with a ring map ι : 𝔽_q → E, p ≢ 0 (mod q) gives p^(q−1) = 1 (Fermat), so when
  (q − 1) | m the factor p^m in the n-th power residue criterion (NthRecipPow) disappears:
    ψ(q^(−e)) = A^m,   A = ∏_(i ≤ k) J(ψ^i, ψ)·ψ(ι(−1)),   q^e = n m + 1,
  i.e. χ_p(q)^(−e) ≡ A^((q^e − 1)/n) (mod q) for the element A that is primary by lang/PrimA.
    fermat_unit   x ≠ 0 in 𝔽_q ⇒ x^(q−1) = 1
    iota_nsm      a ring map sends n·1 to n·1
    pp_nsm        P = Σ_(x ∈ 𝔽_p) 1 = p·1
    pp_pow        P^((q−1)t) = 1 in E
    nth_eis       ψ(q^(−e)) = A^m when m = (q − 1)t
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.NthRecipPow
import lang.TeichChar3
import lib.RingTac

namespace NthEis

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob CharSumGen

/-- **Fermat with cancellation**: x ≠ 0 in 𝔽_q (q = k' + 2 prime) ⇒ x^(q−1) = 1. -/
theorem fermat_unit (k' : Nat) (hq : ∀ d, Dv d (k' + 1 + 1) → d = 1 ∨ d = k' + 1 + 1) (x : Zp (k' + 1))
    (hx : x ≠ (ring (k' + 1)).zero) : pw (ring (k' + 1)) x (k' + 1) = (ring (k' + 1)).one := by
  have hf : (ring (k' + 1)).mul (pw (ring (k' + 1)) x (k' + 1)) x = x := ZMod.fermat k' hq x
  have hz : (ring (k' + 1)).mul ((ring (k' + 1)).add (pw (ring (k' + 1)) x (k' + 1)) ((ring (k' + 1)).neg (ring (k' + 1)).one)) x
      = (ring (k' + 1)).zero := by
    calc (ring (k' + 1)).mul ((ring (k' + 1)).add (pw (ring (k' + 1)) x (k' + 1)) ((ring (k' + 1)).neg (ring (k' + 1)).one)) x
        = (ring (k' + 1)).add ((ring (k' + 1)).mul (pw (ring (k' + 1)) x (k' + 1)) x) ((ring (k' + 1)).neg x) := by lib_ring
      _ = (ring (k' + 1)).add x ((ring (k' + 1)).neg x) := by rw [hf]
      _ = (ring (k' + 1)).zero := by lib_ring
  cases ZMod.nozd k' hq _ _ hz with
  | inl h =>
    calc pw (ring (k' + 1)) x (k' + 1)
        = (ring (k' + 1)).add ((ring (k' + 1)).add (pw (ring (k' + 1)) x (k' + 1)) ((ring (k' + 1)).neg (ring (k' + 1)).one))
            (ring (k' + 1)).one := by lib_ring
      _ = (ring (k' + 1)).add (ring (k' + 1)).zero (ring (k' + 1)).one := by rw [h]
      _ = (ring (k' + 1)).one := by lib_ring
  | inr h => exact absurd h hx

section Hom
variable {R S : Type} (T : CRing R) (E : CRing S) (ι : R → S)

/-- a ring map sends n·1 to n·1. -/
theorem iota_nsm (hadd : ∀ a b, ι (T.add a b) = E.add (ι a) (ι b)) (hone : ι T.one = E.one) (hzero : ι T.zero = E.zero) :
    ∀ n, ι (nsm T n T.one) = nsm E n E.one
  | 0 => hzero
  | n + 1 => by
    show ι (T.add (nsm T n T.one) T.one) = E.add (nsm E n E.one) E.one
    rw [hadd, hone, iota_nsm hadd hone hzero n]

/-- a ring map commutes with powers. -/
theorem iota_pw (hmul : ∀ a b, ι (T.mul a b) = E.mul (ι a) (ι b)) (hone : ι T.one = E.one) (x : R) :
    ∀ k, ι (pw T x k) = pw E (ι x) k
  | 0 => hone
  | k + 1 => by
    show ι (T.mul (pw T x k) x) = E.mul (pw E (ι x) k) (ι x)
    rw [hmul, iota_pw hmul hone x k]
end Hom

theorem pw_one {S : Type} (E : CRing S) : ∀ t, pw E E.one t = E.one
  | 0 => rfl
  | t + 1 => by
    show E.mul (pw E E.one t) E.one = E.one
    rw [pw_one E t]
    lib_ring

/-- P = Σ_(x ∈ 𝔽_p) 1 = p·1. -/
theorem pp_nsm {S : Type} (E : CRing S) (j : Nat) : Pp E j = nsm E (j + 1 + 1 + 1) E.one :=
  TeichChar.sum_one_allZ E (j + 1 + 1) (j + 1 + 1 + 1)

/-- **P^((q−1)t) = 1** in E when p ≢ 0 (mod q). -/
theorem pp_pow {S : Type} (E : CRing S) (j k' : Nat) (hq : ∀ d, Dv d (k' + 1 + 1) → d = 1 ∨ d = k' + 1 + 1)
    (ι : Zp (k' + 1) → S) (hadd : ∀ a b, ι ((ring (k' + 1)).add a b) = E.add (ι a) (ι b))
    (hmul : ∀ a b, ι ((ring (k' + 1)).mul a b) = E.mul (ι a) (ι b)) (hone : ι (ring (k' + 1)).one = E.one)
    (hzero : ι (ring (k' + 1)).zero = E.zero)
    (hp : nsm (ring (k' + 1)) (j + 1 + 1 + 1) (ring (k' + 1)).one ≠ (ring (k' + 1)).zero) (t : Nat) :
    pw E (Pp E j) ((k' + 1) * t) = E.one := by
  rw [pp_nsm E j, ← iota_nsm (ring (k' + 1)) E ι hadd hone hzero (j + 1 + 1 + 1), ← TwoPower.pwpow,
    ← iota_pw (ring (k' + 1)) E ι hmul hone _ (k' + 1), fermat_unit k' hq _ hp, hone]
  exact pw_one E t

/-- **Eisenstein's relation for every n**: if q^e = n m + 1 with (q − 1) | m and p ≢ 0 (mod q), then
    ψ(q^(−e)) = A^m, A = ∏_(i ≤ k) J(ψ^i, ψ)·ψ(ι(−1)) (n = k + 2). -/
theorem nth_eis {S : Type} (E : CRing S) (j : Nat) (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
    (ψ : Zp (j + 1 + 1) → S)
    (hm : ∀ x y, ψ ((ring (j + 1 + 1)).mul x y) = E.mul (ψ x) (ψ y)) (h1 : ψ (ring (j + 1 + 1)).one = E.one)
    (h0 : ψ (ring (j + 1 + 1)).zero = E.zero) (hs : sumK E ψ (LL j) = E.zero) (k : Nat)
    (hnt : ∀ i, i < k → sumK E (fun a => pw E (ψ a) (i + 2)) (LL j) = E.zero) (hinv : ∀ x, pw E (ψ x) (k + 1) = ψ (iv j x))
    (k' : Nat) (hq : ∀ d, Dv d (k' + 1 + 1) → d = 1 ∨ d = k' + 1 + 1) (hE : nsm E (k' + 1 + 1) E.one = E.zero) (e : Nat)
    (hfix : ∀ a, pw E (ψ a) ((k' + 1 + 1) ^ e) = ψ a)
    (hQ : nsm (ring (j + 1 + 1)) ((k' + 1 + 1) ^ e) (ring (j + 1 + 1)).one ≠ (ring (j + 1 + 1)).zero)
    (m : Nat) (hqn : (k' + 1 + 1) ^ e = (k + 2) * m + 1)
    (ι : Zp (k' + 1) → S) (hadd : ∀ a b, ι ((ring (k' + 1)).add a b) = E.add (ι a) (ι b))
    (hmul : ∀ a b, ι ((ring (k' + 1)).mul a b) = E.mul (ι a) (ι b)) (hone : ι (ring (k' + 1)).one = E.one)
    (hzero : ι (ring (k' + 1)).zero = E.zero)
    (hp : nsm (ring (k' + 1)) (j + 1 + 1 + 1) (ring (k' + 1)).one ≠ (ring (k' + 1)).zero) (t : Nat) (ht : m = (k' + 1) * t) :
    ψ (pw (ring (j + 1 + 1)) (nsm (ring (j + 1 + 1)) ((k' + 1 + 1) ^ e) (ring (j + 1 + 1)).one) (j + 1)) =
      pw E (E.mul (jpr E j ψ k) (ψ (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)))) m := by
  rw [CharSumGen.nth_recip_pow E j hpr ψ hm h1 h0 hs k hnt hinv k' hq hE e hfix hQ m hqn, Frobenius.pw_mul, ht,
    pp_pow E j k' hq ι hadd hmul hone hzero hp t]
  lib_ring

end NthEis

#print axioms NthEis.fermat_unit
#print axioms NthEis.iota_nsm
#print axioms NthEis.iota_pw
#print axioms NthEis.pw_one
#print axioms NthEis.pp_nsm
#print axioms NthEis.pp_pow
#print axioms NthEis.nth_eis
