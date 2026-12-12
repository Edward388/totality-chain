/-
  hodge/HalfPair3.lean — T41 (goal G529b-q, piece 4): the identity S·(c̄ − 2) = P·H for an odd "character" f on
  0, …, p − 1 (p = 2q + 1), over a commutative ring, from HalfPair.half_pair and HalfPair2.even_odd:
    combine      S = 2T − PH, S = c(4T − PH), c·c̄ = 1 ⇒ S(c̄ − 2) = PH,
    sum_lin2     Σ (2w − P) f = 2T − P·H,     sum_lin4   Σ (4w − P) f = 4T − P·H,
    chi_ident    Σ_{b<p} w(b) f(b) · (c̄ − 2) = P · Σ_{a<q+1} f(a).
  With f = χ odd (c = χ(2)), w = a, P = p: S·(χ̄(2) − 2) = p·H, so S ≠ 0 ⇔ H ≠ 0.

  Lean 4 core plus hodge/HalfPair, hodge/HalfPair2, hodge/SignParity (two_mul').
-/
import hodge.HalfPair
import hodge.HalfPair2
import hodge.SignParity

namespace HalfPair3
open DetChain NSChain LibRing HalfPair HalfPair2

section Gen
variable {R : Type} (K : CRing R)

/-- **S = 2T − PH, S = c(4T − PH), c c̄ = 1 ⇒ S (c̄ − 2) = PH** -/
theorem combine (S T H P c cb : R) (h1 : S = K.add (K.add T T) (K.neg (K.mul P H)))
    (h2 : S = K.mul c (K.add (K.add (K.add T T) (K.add T T)) (K.neg (K.mul P H)))) (hc : K.mul c cb = K.one) :
    K.mul S (K.add cb (K.neg (K.add K.one K.one))) = K.mul P H := by
  have hT : K.add T T = K.add S (K.mul P H) := by rw [h1]; lib_ring
  rw [hT] at h2
  have key : K.mul S cb = K.add (K.add S S) (K.mul P H) := by
    calc K.mul S cb
        = K.mul (K.mul c (K.add (K.add (K.add S (K.mul P H)) (K.add S (K.mul P H))) (K.neg (K.mul P H)))) cb :=
          congrArg (fun x => K.mul x cb) h2
      _ = K.mul (K.mul c cb) (K.add (K.add (K.add S (K.mul P H)) (K.add S (K.mul P H))) (K.neg (K.mul P H))) := by
          lib_ring
      _ = K.add (K.add S S) (K.mul P H) := by rw [hc]; lib_ring
  calc K.mul S (K.add cb (K.neg (K.add K.one K.one))) = K.add (K.mul S cb) (K.neg (K.add S S)) := by lib_ring
    _ = K.mul P H := by rw [key]; lib_ring

/-- Σ (2w − P) f = 2T − P·H -/
theorem sum_lin2 (f w : Nat → R) (P : R) (n : Nat) :
    sumN K (fun a => K.mul (K.add (K.add (w a) (w a)) (K.neg P)) (f a)) n
      = K.add (K.add (sumN K (fun a => K.mul (w a) (f a)) n) (sumN K (fun a => K.mul (w a) (f a)) n))
          (K.neg (K.mul P (sumN K f n))) := by
  have e : ∀ a, K.mul (K.add (K.add (w a) (w a)) (K.neg P)) (f a)
      = K.add (K.add (K.mul (w a) (f a)) (K.mul (w a) (f a))) (K.neg (K.mul P (f a))) := fun a => by lib_ring
  rw [sumN_ext K _ _ e n, sumN_add K, sumN_add K, sumN_neg K, sumN_mul_left K]

/-- Σ (4w − P) f = 4T − P·H -/
theorem sum_lin4 (f w : Nat → R) (P : R) (n : Nat) :
    sumN K (tm K w f P) n
      = K.add (K.add (K.add (sumN K (fun a => K.mul (w a) (f a)) n) (sumN K (fun a => K.mul (w a) (f a)) n))
          (K.add (sumN K (fun a => K.mul (w a) (f a)) n) (sumN K (fun a => K.mul (w a) (f a)) n)))
          (K.neg (K.mul P (sumN K f n))) := by
  have e : ∀ a, tm K w f P a
      = K.add (K.add (K.add (K.mul (w a) (f a)) (K.mul (w a) (f a))) (K.add (K.mul (w a) (f a)) (K.mul (w a) (f a))))
          (K.neg (K.mul P (f a))) := fun a => by
    show K.mul (K.add (K.add (K.add (w a) (w a)) (K.add (w a) (w a))) (K.neg P)) (f a) = _
    lib_ring
  rw [sumN_ext K _ _ e n, sumN_add K, sumN_add K, sumN_add K, sumN_neg K, sumN_mul_left K]

theorem nat_q (q : Nat) : q + 1 + q = 2 * q + 1 := by
  rw [Nat.add_right_comm q 1 q, SignParity.two_mul' q]

/-- **S·(c̄ − 2) = P·H** -/
theorem chi_ident (q : Nat) (f w : Nat → R) (c cb P : R) (hc : K.mul c cb = K.one) (hf0 : f 0 = K.zero)
    (hf : ∀ a b, a + b = 2 * q + 1 → f b = K.neg (f a))
    (hw : ∀ a b, a + b = 2 * q + 1 → w b = K.add P (K.neg (w a)))
    (h2f : ∀ a, f (2 * a) = K.mul c (f a)) (h2w : ∀ a, w (2 * a) = K.add (w a) (w a)) :
    K.mul (sumN K (fun b => K.mul (w b) (f b)) (2 * q + 1)) (K.add cb (K.neg (K.add K.one K.one)))
      = K.mul P (sumN K f (q + 1)) := by
  have hqq : q + q + 1 = 2 * q + 1 := congrArg (· + 1) (SignParity.two_mul' q)
  have h1 := half_pair K q f w P hf0 (fun a b h => hf a b (h.trans hqq)) (fun a b h => hw a b (h.trans hqq))
  rw [nat_q q, sum_lin2 K f w P (q + 1)] at h1
  have h2 := even_odd K q f w c P hf0 hf hw h2f h2w
  rw [sum_lin4 K f w P (q + 1)] at h2
  exact combine K _ _ _ P c cb h1 h2 hc

end Gen

end HalfPair3

#print axioms HalfPair3.combine
#print axioms HalfPair3.sum_lin2
#print axioms HalfPair3.sum_lin4
#print axioms HalfPair3.nat_q
#print axioms HalfPair3.chi_ident
