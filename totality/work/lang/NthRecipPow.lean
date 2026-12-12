/-
  lang/NthRecipPow — T49, cycle 625: **the n-th power residue criterion for every prime q ∤ np** (any residue class of q mod n).
  If q^f ≡ 1 (mod n) (f the order of q, or any multiple), iterate the Frobenius:
    frob_sum_pow     (Σ x_a)^(q^e) = Σ x_a^(q^e) in E[C_p], char E = q
    gauss_frob_pow   ψ^(q^e) = ψ ⇒ G_ψ^(q^e) = ψ(q^(−e)) G_ψ
    nth_recip_pow    q^e = n·m + 1 ⇒ ψ(q^(−e)) = (A·p)^m,  A = (∏_{i≤k} J(ψ^i, ψ))·ψ(ι(−1))
  (NthRecip is e = 1; for q of order f mod n this gives ψ(q)^f, i.e. the n-th power residue symbol of q up to f-th roots of unity,
  and q is an n-th power mod p ⇒ (A·p)^((q^f − 1)/n) = 1 in E = 𝔽_{q^f}.)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.NthRecip

namespace GroupRingFrob

open FTAChain ZMod YMChain FiniteRecChain DetChain GroupRing Frobenius

variable {S : Type} (E : CRing S) (j : Nat)

theorem frob_sum_pow (k : Nat) (hq : ∀ d, Dv d (k + 1 + 1) → d = 1 ∨ d = k + 1 + 1) (hE : nsm E (k + 1 + 1) E.one = E.zero) :
    ∀ e {A : Type} (f : A → V S (j + 1 + 1)) (l : List A),
      pw (gring E (j + 1)) (sumK (gring E (j + 1)) f l) ((k + 1 + 1) ^ e) = sumK (gring E (j + 1)) (fun a => pw (gring E (j + 1)) (f a) ((k + 1 + 1) ^ e)) l
  | 0, _, f, l => by
    show (gring E (j + 1)).mul (gring E (j + 1)).one _ = _
    rw [(gring E (j + 1)).one_mul]
    exact (sumK_ext _ _ _ (fun a => (gring E (j + 1)).one_mul (f a)) l).symm
  | e + 1, _, f, l => by
    rw [show (k + 1 + 1) ^ (e + 1) = (k + 1 + 1) ^ e * (k + 1 + 1) from rfl, ← TwoPower.pwpow, frob_sum_pow k hq hE e f l,
      frob_sum E (j + 1) k hq hE]
    exact sumK_ext _ _ _ (fun a => TwoPower.pwpow _ _ _ _) l

theorem gauss_frob_pow (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (k : Nat) (hq : ∀ d, Dv d (k + 1 + 1) → d = 1 ∨ d = k + 1 + 1)
    (hE : nsm E (k + 1 + 1) E.one = E.zero) (e : Nat) (ψ : Zp (j + 1) → S)
    (hmul : ∀ a b, ψ ((ring (j + 1)).mul a b) = E.mul (ψ a) (ψ b)) (hfix : ∀ a, pw E (ψ a) ((k + 1 + 1) ^ e) = ψ a)
    (hQ : nsm (ring (j + 1)) ((k + 1 + 1) ^ e) (ring (j + 1)).one ≠ (ring (j + 1)).zero) :
    pw (gring E (j + 1)) (gauss E j ψ) ((k + 1 + 1) ^ e) =
      gmul E (j + 1) (mono E (j + 1) (ring (j + 1)).zero (ψ (pw (ring (j + 1)) (nsm (ring (j + 1)) ((k + 1 + 1) ^ e) (ring (j + 1)).one) j))) (gauss E j ψ) := by
  generalize hQd : nsm (ring (j + 1)) ((k + 1 + 1) ^ e) (ring (j + 1)).one = Q at hQ
  have hinv := inv_exists j hpr Q hQ
  generalize hQi : pw (ring (j + 1)) Q j = Qi at hinv
  -- LHS = Σ_a mono (Q a) (ψ a)
  have hL : pw (gring E (j + 1)) (gauss E j ψ) ((k + 1 + 1) ^ e) = sumK (gring E (j + 1)) (fun a => mono E (j + 1) ((ring (j + 1)).mul Q a) (ψ a)) (L (j + 1)) := by
    unfold gauss
    rw [frob_sum_pow E j k hq hE e]
    apply sumK_ext; intro a
    rw [mono_pow, hfix, nsm_eq_mul, hQd]
  -- reindex a = Qi b
  have hc := CMInert.complete_allZ (j + 1) (gring E (j + 1))
  have hre := reindex (gring E (j + 1)) (L (j + 1)) hc (fun b => (ring (j + 1)).mul Qi b) (fun a => (ring (j + 1)).mul Q a)
    (fun b => by show (ring (j + 1)).mul Q ((ring (j + 1)).mul Qi b) = b
                 calc _ = (ring (j + 1)).mul ((ring (j + 1)).mul Qi Q) b := by lib_ring
                   _ = b := by rw [hinv]; lib_ring)
    (fun a => by show (ring (j + 1)).mul Qi ((ring (j + 1)).mul Q a) = a
                 calc _ = (ring (j + 1)).mul ((ring (j + 1)).mul Qi Q) a := by lib_ring
                   _ = a := by rw [hinv]; lib_ring)
    (fun a => mono E (j + 1) ((ring (j + 1)).mul Q a) (ψ a))
  rw [hL, ← hre]
  unfold gauss
  show _ = (gring E (j + 1)).mul (mono E (j + 1) (ring (j + 1)).zero (ψ Qi)) (sumK (gring E (j + 1)) (fun a => mono E (j + 1) a (ψ a)) (L (j + 1)))
  rw [mul_sumK]
  apply sumK_ext; intro b
  show _ = gmul E (j + 1) (mono E (j + 1) (ring (j + 1)).zero (ψ Qi)) (mono E (j + 1) b (ψ b))
  rw [mono_mul, ← hmul]
  have e1 : (ring (j + 1)).mul Q ((ring (j + 1)).mul Qi b) = (ring (j + 1)).add (ring (j + 1)).zero b := by
    calc _ = (ring (j + 1)).mul ((ring (j + 1)).mul Qi Q) b := by lib_ring
      _ = _ := by rw [hinv]; lib_ring
  rw [e1]

end GroupRingFrob

namespace CharSumGen

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob

variable {S : Type} (E : CRing S) (j : Nat)

/-- **The n-th power residue criterion at q^e ≡ 1 (mod n).** -/
theorem nth_recip_pow (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1) (ψ : Zp (j + 1 + 1) → S)
    (hm : ∀ x y, ψ ((ring (j + 1 + 1)).mul x y) = E.mul (ψ x) (ψ y)) (h1 : ψ (ring (j + 1 + 1)).one = E.one)
    (h0 : ψ (ring (j + 1 + 1)).zero = E.zero) (hs : sumK E ψ (LL j) = E.zero) (k : Nat)
    (hnt : ∀ i, i < k → sumK E (fun a => pw E (ψ a) (i + 2)) (LL j) = E.zero) (hinv : ∀ x, pw E (ψ x) (k + 1) = ψ (iv j x))
    (k' : Nat) (hq : ∀ d, Dv d (k' + 1 + 1) → d = 1 ∨ d = k' + 1 + 1) (hE : nsm E (k' + 1 + 1) E.one = E.zero) (e : Nat)
    (hfix : ∀ a, pw E (ψ a) ((k' + 1 + 1) ^ e) = ψ a) (hQ : nsm (ring (j + 1 + 1)) ((k' + 1 + 1) ^ e) (ring (j + 1 + 1)).one ≠ (ring (j + 1 + 1)).zero)
    (m : Nat) (hqn : (k' + 1 + 1) ^ e = (k + 2) * m + 1) :
    ψ (pw (ring (j + 1 + 1)) (nsm (ring (j + 1 + 1)) ((k' + 1 + 1) ^ e) (ring (j + 1 + 1)).one) (j + 1)) =
      pw E (E.mul (E.mul (jpr E j ψ k) (ψ (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)))) (Pp E j)) m := by
  have hF := gauss_frob_pow E (j + 1) hpr k' hq hE e ψ hm hfix hQ
  rw [gauss_Gv] at hF
  have hP : pw (gring E (j + 1 + 1)) (Gv j ψ) ((k' + 1 + 1) ^ e) = (gring E (j + 1 + 1)).mul (pw (gring E (j + 1 + 1)) (pw (gring E (j + 1 + 1)) (Gv j ψ) (k + 2)) m) (Gv j ψ) := by
    rw [hqn, TwoPower.pwpow]; rfl
  rw [hP, gpow_n E j hpr ψ hm h1 h0 hs k hnt hinv] at hF
  have hX := powXG E j (E.mul (jpr E j ψ k) (ψ (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)))) (Gv j ψ) (XG E j ψ hs) m
  have hF' := hX.symm.trans hF
  have hc : gt E (j + 1 + 1) (gmul E (j + 1 + 1) (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero
        (pw E (E.mul (E.mul (jpr E j ψ k) (ψ (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)))) (Pp E j)) m)) (Gv j ψ)) (ring (j + 1 + 1)).one =
      gt E (j + 1 + 1) (gmul E (j + 1 + 1) (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero
        (ψ (pw (ring (j + 1 + 1)) (nsm (ring (j + 1 + 1)) ((k' + 1 + 1) ^ e) (ring (j + 1 + 1)).one) (j + 1)))) (Gv j ψ)) (ring (j + 1 + 1)).one :=
    congrArg (fun u => gt E (j + 1 + 1) u (ring (j + 1 + 1)).one) hF'
  rw [gt_mono0, gt_mono0] at hc
  unfold Gv at hc
  rw [gt_tb, h1] at hc
  calc _ = E.mul (ψ (pw (ring (j + 1 + 1)) (nsm (ring (j + 1 + 1)) ((k' + 1 + 1) ^ e) (ring (j + 1 + 1)).one) (j + 1))) E.one := by lib_ring
    _ = E.mul (pw E (E.mul (E.mul (jpr E j ψ k) (ψ (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)))) (Pp E j)) m) E.one := hc.symm
    _ = _ := by lib_ring

end CharSumGen

#print axioms GroupRingFrob.frob_sum_pow
#print axioms GroupRingFrob.gauss_frob_pow
#print axioms CharSumGen.nth_recip_pow
