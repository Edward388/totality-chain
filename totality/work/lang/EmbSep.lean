/-
  lang/EmbSep — an irreducible polynomial over 𝔽_ℓ is separable (LGL P2d-0, T4, Tr23d-4a: the simple root needed to
  lift the embedding of the unramified tower). For h̄ = (h0 :: hs) ++ [1] irreducible of degree d over ℤ/ℓ,
      A h̄ + u h̄′ = 1   for some A, u ∈ (ℤ/ℓ)[x]                                                 (sep_irr)
  (lang/DerProd.Sep). X^q − X with q = ℓ^d has derivative q X^(q−1) − 1 = −1 (q ≡ 0, der_xq), so it is separable
  (sep_xq), and h̄ divides it (lang/FrobDiv), so h̄ is separable (DerProd.sep_factor).
    nat1_nsm, nat1_add, nat1_mul, nat1_pow, coef_rep_lt, der_xq, sep_xq, mul_one', sep_irr
  Lean 4 core plus lang/EmbFq and lang/DerProd; proofs by hand (lib_ring), no axioms.
-/
import lang.EmbFq
import lang.DerProd

namespace EmbSep

open DetChain
open Found.Mot57 (coef Ext ext_trans)
open Found.Mot58 (addR scal mulR coef_add coef_scal mul_congr_r)
open Found.Mot60 (ZTest PolT mk polRing mk_val)
open HenselPoly (derivP)
open DerivCoef (nat1 coef_derivP)
open DerProd (Sep)

section
variable {R : Type} (K : CRing R)

theorem nat1_nsm : ∀ n, nat1 K n = Frobenius.nsm K n K.one
  | 0 => rfl
  | n + 1 => congrArg (fun a => K.add a K.one) (nat1_nsm n)

theorem nat1_add (a : Nat) : ∀ b, nat1 K (a + b) = K.add (nat1 K a) (nat1 K b)
  | 0 => by
    show nat1 K a = K.add (nat1 K a) K.zero
    lib_ring
  | b + 1 => by
    show K.add (nat1 K (a + b)) K.one = K.add (nat1 K a) (K.add (nat1 K b) K.one)
    rw [nat1_add a b]
    lib_ring

theorem nat1_mul (a : Nat) : ∀ b, nat1 K (a * b) = K.mul (nat1 K a) (nat1 K b)
  | 0 => by
    show K.zero = K.mul (nat1 K a) K.zero
    lib_ring
  | b + 1 => by
    show nat1 K (a * b + a) = K.mul (nat1 K a) (K.add (nat1 K b) K.one)
    rw [nat1_add, nat1_mul a b]
    lib_ring

theorem coef_rep_lt : ∀ k i, i < k → coef K (List.replicate k K.zero ++ [K.one]) i = K.zero
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | k + 1, i + 1, h => coef_rep_lt k i (Nat.lt_of_succ_lt_succ h)

/-- (X^(n+2) − X)′ = −1 when n + 2 = 0 in K. -/
theorem der_xq (n : Nat) (h0n : nat1 K (n + 1 + 1) = K.zero) : Ext K (derivP K (SplitXq.xq K n)) [K.neg K.one] := fun i => by
  rw [coef_derivP]
  show K.mul (nat1 K (i + 1)) (coef K (addR K (List.replicate (n + 1 + 1) K.zero ++ [K.one]) [K.zero, K.neg K.one]) (i + 1))
    = coef K [K.neg K.one] i
  rw [coef_add]
  cases i with
  | zero =>
    show K.mul (K.add K.zero K.one) (K.add (coef K (List.replicate (n + 1 + 1) K.zero ++ [K.one]) 1) (K.neg K.one)) = K.neg K.one
    rw [coef_rep_lt K (n + 1 + 1) 1 (Nat.succ_lt_succ (Nat.zero_lt_succ n))]
    lib_ring
  | succ i =>
    show K.mul (nat1 K (i + 1 + 1)) (K.add (coef K (List.replicate (n + 1 + 1) K.zero ++ [K.one]) (i + 1 + 1)) K.zero) = K.zero
    cases UnramGal.tri (i + 1 + 1) (n + 1 + 1) with
    | inl hlt =>
      rw [coef_rep_lt K _ _ hlt]
      lib_ring
    | inr h2 =>
      cases h2 with
      | inl e =>
        rw [e, SplitXq.coef_rep_eq, h0n]
        lib_ring
      | inr hgt =>
        rw [SplitXq.coef_rep_gt K _ _ hgt]
        lib_ring

/-- X^(n+2) − X is separable when n + 2 = 0 in K. -/
theorem sep_xq (n : Nat) (h0n : nat1 K (n + 1 + 1) = K.zero) : Sep K (SplitXq.xq K n) :=
  Exists.intro [] (Exists.intro [K.neg K.one]
    (ext_trans K _ _ _ (mul_congr_r K _ _ (der_xq K n h0n) [K.neg K.one]) (fun i => by
      show coef K (addR K (scal K (K.neg K.one) [K.neg K.one]) [K.zero]) i = coef K [K.one] i
      rw [coef_add, coef_scal]
      cases i with
      | zero =>
        show K.add (K.mul (K.neg K.one) (K.neg K.one)) K.zero = K.one
        lib_ring
      | succ i =>
        show K.add (K.mul (K.neg K.one) K.zero) K.zero = K.zero
        lib_ring)))

end

theorem mul_one' (n : Nat) : n * 1 = n := UnramGal.zero_add' n

theorem nat1_pow (j : Nat) (k : Nat) : nat1 (ZMod.ring (j + 1)) ((j + 1 + 1) ^ (k + 1)) = (ZMod.ring (j + 1)).zero := by
  show nat1 (ZMod.ring (j + 1)) ((j + 1 + 1) ^ k * (j + 1 + 1)) = (ZMod.ring (j + 1)).zero
  rw [nat1_mul, nat1_nsm (ZMod.ring (j + 1)) (j + 1 + 1), ZMod.char_p]
  lib_ring

/-- **an irreducible polynomial over 𝔽_ℓ is separable.** -/
theorem sep_irr (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (h0 : ZMod.Zp (j + 1))
    (hs : List (ZMod.Zp (j + 1)))
    (hirr : LibIrrDomain.Irr (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))) (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) ((h0 :: hs) ++ [(ZMod.ring (j + 1)).one]))) :
    Sep (ZMod.ring (j + 1)) ((h0 :: hs) ++ [(ZMod.ring (j + 1)).one]) := by
  obtain ⟨n, hn⟩ := EmbFq.pow2 j hs.length
  obtain ⟨Q, hQ⟩ := FrobDiv.frob_div j hpr h0 hs hirr 1
  rw [mul_one', hn, EmbFq.xq_mk] at hQ
  have h0n : nat1 (ZMod.ring (j + 1)) (n + 1 + 1) = (ZMod.ring (j + 1)).zero := by
    rw [← hn]
    exact nat1_pow j hs.length
  exact DerProd.sep_factor (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (SplitXq.xq (ZMod.ring (j + 1)) n) Q.1
    ((h0 :: hs) ++ [(ZMod.ring (j + 1)).one]) (sep_xq (ZMod.ring (j + 1)) n h0n)
    (hQ.trans (congrArg (fun x => (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))).mul x
      (PolQuotZ.Gm (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs))) (mk_val _ _ Q).symm))

end EmbSep

#print axioms EmbSep.nat1_nsm
#print axioms EmbSep.nat1_add
#print axioms EmbSep.nat1_mul
#print axioms EmbSep.coef_rep_lt
#print axioms EmbSep.der_xq
#print axioms EmbSep.sep_xq
#print axioms EmbSep.mul_one'
#print axioms EmbSep.nat1_pow
#print axioms EmbSep.sep_irr
