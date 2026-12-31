/-
  lang/FrobZeta2 — LGL Shimura step E9 (genus 2: the point counts satisfy a linear recurrence, i.e. the zeta function is
  rational). With the shift operators (S − r) f (n) = f(n + 1) − r f(n) (dS) composed over a list of roots (appL):
      (S − r_1) ⋯ (S − r_k) applied to n ↦ κ x^n is n ↦ κ Π_i (x − r_i) x^n                  (appL_pw)
  and the composite is additive (appL_add). Hence for N_n = 1^n + q^n − (a^n + b^n + c^n + d^n) (the Lefschetz count of a
  genus 2 curve over F_q with Frobenius roots a, b, c, d; lang/FrobPow4)
      (S − 1)(S − q)(S − a)(S − b)(S − c)(S − d) N = 0                                        (zeta_rec)
  so Σ N_n T^n / n is the logarithm of a rational function with numerator of degree 4 and denominator (1 − T)(1 − qT):
  the genus 2 analogue of lang/ZetaQuartic.
    dS, appL, prodL, appL_ext, appL_pw, appL_add, nseq, nseq_split, zeta_rec
  Lean 4 core plus lang/FrobPow4; proofs by hand (lib_ring), no axioms.
-/
import lang.FrobPow4

namespace FrobZeta2

open DetChain LibRing FrobPow4

section
variable {R : Type} (K : CRing R)

/-- (S − r) f. -/
def dS (r : R) (f : Nat → R) (n : Nat) : R := K.add (f (n + 1)) (K.neg (K.mul r (f n)))

/-- the composite of the shift operators over a list of roots. -/
def appL : List R → (Nat → R) → Nat → R
  | [], f => f
  | r :: rs, f => dS K r (appL rs f)

/-- Π_i (x − r_i). -/
def prodL (x : R) : List R → R
  | [] => K.one
  | r :: rs => K.mul (K.add x (K.neg r)) (prodL x rs)

theorem appL_ext : ∀ (rs : List R) (f g : Nat → R), (∀ m, f m = g m) → ∀ n, appL K rs f n = appL K rs g n
  | [], _, _, h, n => h n
  | r :: rs, f, g, h, n => by
    show K.add (appL K rs f (n + 1)) (K.neg (K.mul r (appL K rs f n)))
      = K.add (appL K rs g (n + 1)) (K.neg (K.mul r (appL K rs g n)))
    rw [appL_ext rs f g h (n + 1), appL_ext rs f g h n]

theorem a_pw (k x r P Q : R) : K.add (K.mul (K.mul k P) (K.mul Q x)) (K.neg (K.mul r (K.mul (K.mul k P) Q)))
    = K.mul (K.mul k (K.mul (K.add x (K.neg r)) P)) Q := by lib_ring

theorem a_one (k Q : R) : K.mul k Q = K.mul (K.mul k K.one) Q := by lib_ring

/-- **the shift operators act on κ x^n by Π (x − r_i).** -/
theorem appL_pw : ∀ (rs : List R) (k x : R) (n : Nat),
    appL K rs (fun m => K.mul k (FrobPow4.pw K x m)) n = K.mul (K.mul k (prodL K x rs)) (FrobPow4.pw K x n)
  | [], k, x, n => a_one K k (FrobPow4.pw K x n)
  | r :: rs, k, x, n => by
    show K.add (appL K rs (fun m => K.mul k (FrobPow4.pw K x m)) (n + 1)) (K.neg (K.mul r (appL K rs (fun m => K.mul k (FrobPow4.pw K x m)) n)))
      = K.mul (K.mul k (K.mul (K.add x (K.neg r)) (prodL K x rs))) (FrobPow4.pw K x n)
    rw [appL_pw rs k x (n + 1), appL_pw rs k x n, FrobPow4.pw1]
    exact a_pw K k x r (prodL K x rs) (FrobPow4.pw K x n)

theorem a_add (u v w z r : R) : K.add (K.add u v) (K.neg (K.mul r (K.add w z)))
    = K.add (K.add u (K.neg (K.mul r w))) (K.add v (K.neg (K.mul r z))) := by lib_ring

/-- **the composite is additive.** -/
theorem appL_add : ∀ (rs : List R) (f g : Nat → R) (n : Nat),
    appL K rs (fun m => K.add (f m) (g m)) n = K.add (appL K rs f n) (appL K rs g n)
  | [], _, _, _ => rfl
  | r :: rs, f, g, n => by
    show K.add (appL K rs (fun m => K.add (f m) (g m)) (n + 1)) (K.neg (K.mul r (appL K rs (fun m => K.add (f m) (g m)) n)))
      = K.add (K.add (appL K rs f (n + 1)) (K.neg (K.mul r (appL K rs f n))))
        (K.add (appL K rs g (n + 1)) (K.neg (K.mul r (appL K rs g n))))
    rw [appL_add rs f g (n + 1), appL_add rs f g n]
    exact a_add K _ _ _ _ r

/-- N_n = 1^n + q^n − (a^n + b^n + c^n + d^n). -/
def nseq (q a b c d : R) (n : Nat) : R :=
  K.add (K.add (FrobPow4.pw K K.one n) (FrobPow4.pw K q n)) (K.neg (ps K a b c d n))

theorem nseq_split (q a b c d : R) (m : Nat) : nseq K q a b c d m
    = K.add (K.add (K.add (K.add (K.add (K.mul K.one (FrobPow4.pw K K.one m)) (K.mul K.one (FrobPow4.pw K q m)))
        (K.mul (K.neg K.one) (FrobPow4.pw K a m))) (K.mul (K.neg K.one) (FrobPow4.pw K b m))) (K.mul (K.neg K.one) (FrobPow4.pw K c m)))
        (K.mul (K.neg K.one) (FrobPow4.pw K d m)) := by
  show K.add (K.add (FrobPow4.pw K K.one m) (FrobPow4.pw K q m))
      (K.neg (K.add (K.add (K.add (FrobPow4.pw K a m) (FrobPow4.pw K b m)) (FrobPow4.pw K c m)) (FrobPow4.pw K d m))) = _
  lib_ring

/-- **(S − 1)(S − q)(S − a)(S − b)(S − c)(S − d) N = 0: the genus 2 zeta function is rational.** -/
theorem zeta_rec (q a b c d : R) (n : Nat) : appL K [K.one, q, a, b, c, d] (nseq K q a b c d) n = K.zero := by
  rw [appL_ext K [K.one, q, a, b, c, d] _ _ (nseq_split K q a b c d) n]
  rw [appL_add, appL_add, appL_add, appL_add, appL_add, appL_pw, appL_pw, appL_pw, appL_pw, appL_pw, appL_pw]
  show K.add (K.add (K.add (K.add (K.add
      (K.mul (K.mul K.one (prodL K K.one [K.one, q, a, b, c, d])) (FrobPow4.pw K K.one n))
      (K.mul (K.mul K.one (prodL K q [K.one, q, a, b, c, d])) (FrobPow4.pw K q n)))
      (K.mul (K.mul (K.neg K.one) (prodL K a [K.one, q, a, b, c, d])) (FrobPow4.pw K a n)))
      (K.mul (K.mul (K.neg K.one) (prodL K b [K.one, q, a, b, c, d])) (FrobPow4.pw K b n)))
      (K.mul (K.mul (K.neg K.one) (prodL K c [K.one, q, a, b, c, d])) (FrobPow4.pw K c n)))
      (K.mul (K.mul (K.neg K.one) (prodL K d [K.one, q, a, b, c, d])) (FrobPow4.pw K d n)) = K.zero
  show K.add (K.add (K.add (K.add (K.add
      (K.mul (K.mul K.one (K.mul (K.add K.one (K.neg K.one)) (K.mul (K.add K.one (K.neg q)) (K.mul (K.add K.one (K.neg a))
        (K.mul (K.add K.one (K.neg b)) (K.mul (K.add K.one (K.neg c)) (K.mul (K.add K.one (K.neg d)) K.one))))))) (FrobPow4.pw K K.one n))
      (K.mul (K.mul K.one (K.mul (K.add q (K.neg K.one)) (K.mul (K.add q (K.neg q)) (K.mul (K.add q (K.neg a))
        (K.mul (K.add q (K.neg b)) (K.mul (K.add q (K.neg c)) (K.mul (K.add q (K.neg d)) K.one))))))) (FrobPow4.pw K q n)))
      (K.mul (K.mul (K.neg K.one) (K.mul (K.add a (K.neg K.one)) (K.mul (K.add a (K.neg q)) (K.mul (K.add a (K.neg a))
        (K.mul (K.add a (K.neg b)) (K.mul (K.add a (K.neg c)) (K.mul (K.add a (K.neg d)) K.one))))))) (FrobPow4.pw K a n)))
      (K.mul (K.mul (K.neg K.one) (K.mul (K.add b (K.neg K.one)) (K.mul (K.add b (K.neg q)) (K.mul (K.add b (K.neg a))
        (K.mul (K.add b (K.neg b)) (K.mul (K.add b (K.neg c)) (K.mul (K.add b (K.neg d)) K.one))))))) (FrobPow4.pw K b n)))
      (K.mul (K.mul (K.neg K.one) (K.mul (K.add c (K.neg K.one)) (K.mul (K.add c (K.neg q)) (K.mul (K.add c (K.neg a))
        (K.mul (K.add c (K.neg b)) (K.mul (K.add c (K.neg c)) (K.mul (K.add c (K.neg d)) K.one))))))) (FrobPow4.pw K c n)))
      (K.mul (K.mul (K.neg K.one) (K.mul (K.add d (K.neg K.one)) (K.mul (K.add d (K.neg q)) (K.mul (K.add d (K.neg a))
        (K.mul (K.add d (K.neg b)) (K.mul (K.add d (K.neg c)) (K.mul (K.add d (K.neg d)) K.one))))))) (FrobPow4.pw K d n)) = K.zero
  lib_ring

end

end FrobZeta2

#print axioms FrobZeta2.dS
#print axioms FrobZeta2.appL
#print axioms FrobZeta2.prodL
#print axioms FrobZeta2.appL_ext
#print axioms FrobZeta2.a_pw
#print axioms FrobZeta2.a_one
#print axioms FrobZeta2.appL_pw
#print axioms FrobZeta2.a_add
#print axioms FrobZeta2.appL_add
#print axioms FrobZeta2.nseq
#print axioms FrobZeta2.nseq_split
#print axioms FrobZeta2.zeta_rec
