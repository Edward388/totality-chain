/-
  lang/CharSumGen — G2 (T43): Jacobi-sum identities for an arbitrary multiplicative function ψ : 𝔽_p → E (E any commutative ring),
  and their group-ring form in E[C_p].

  p = j + 2 prime, ι(x) = x^(p−2) (ι(0) = 0), Jψ = Σ_t ψ(t) ψ(1 − t), Pp = Σ_a 1 = p·1, X = Pp ζ⁰ − N.
    S_ne      c ≠ 0:  Σ_a ψ(a) ψ(c − a) = ψ(c)² Jψ                          (a ↦ c t)
    S_zero    Σ_a ψ(a) ψ(−a) = ψ(−1) Σ_a ψ(a)²
    D_ne      c ≠ 0, ψ(1) = 1, ψ(0) = 0, Σψ = 0:  Σ_b ψ(c + b) ψ(ι b) = −1     (b ↦ c ι(b), y ↦ 1 + y)
    D_zero    ψ(1) = 1, ψ(0) = 0:  Σ_b ψ(b) ψ(ι b) = Pp − 1
    conv_D    (G_ψ ⋆ G_ψ')(c) = ψ'(−1) Σ_b ψ(c + b) ψ'(b)                     (a ↦ c + b)
    NN, XX    N ⋆ N = Pp N,  X ⋆ X = Pp X
  Specialized to the cubic (CubicChar) and quartic (QuartChar) characters these are the inputs of N(J) = p and of the reciprocity laws.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.GroupRingFrob
import lang.ConicSum

namespace CharSumGen

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob

variable {S : Type} (E : CRing S) (j : Nat)

def iv (x : Zp (j + 1 + 1)) : Zp (j + 1 + 1) := pw (ring (j + 1 + 1)) x (j + 1)
def LL : List (Zp (j + 1 + 1)) := CMInert.allZ (j + 1 + 1) ((j + 1 + 1) + 1)
def Jp (ψ : Zp (j + 1 + 1) → S) : S := sumK E (fun t => E.mul (ψ t) (ψ ((ring (j + 1 + 1)).add (ring (j + 1 + 1)).one ((ring (j + 1 + 1)).neg t)))) (LL j)
def Pp : S := sumK E (fun _ : Zp (j + 1 + 1) => E.one) (LL j)

theorem iv_mul (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1) (x : Zp (j + 1 + 1)) (hx : x ≠ (ring (j + 1 + 1)).zero) : (ring (j + 1 + 1)).mul (iv j x) x = (ring (j + 1 + 1)).one := inv_exists (j + 1) hpr x hx
theorem iv_zero : iv j (ring (j + 1 + 1)).zero = (ring (j + 1 + 1)).zero := HasseCM.pw_zero_succ (ring (j + 1 + 1)) j
theorem iv_mulmul (x y : Zp (j + 1 + 1)) : iv j ((ring (j + 1 + 1)).mul x y) = (ring (j + 1 + 1)).mul (iv j x) (iv j y) := pw_mul (ring (j + 1 + 1)) x y (j + 1)
theorem iv_iv (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1) (x : Zp (j + 1 + 1)) : iv j (iv j x) = x := by
  by_cases hx : x = (ring (j + 1 + 1)).zero
  · rw [hx, iv_zero, iv_zero]
  · show pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) x (j + 1)) (j + 1) = x
    rw [TwoPower.pwpow, show (j + 1) * (j + 1) = (j + 1 + 1) * j + 1 by lib_nat,
      HasseCM.pw_add', ← TwoPower.pwpow, unit_pow (j + 1) hpr x hx, TwoPower.pwone, (ring (j + 1 + 1)).one_mul]
    exact (ring (j + 1 + 1)).one_mul x

theorem sum_scale (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1) (F : Zp (j + 1 + 1) → S) (x0 : Zp (j + 1 + 1)) (hx0 : x0 ≠ (ring (j + 1 + 1)).zero) :
    sumK E (fun x => F ((ring (j + 1 + 1)).mul x0 x)) (LL j) = sumK E F (LL j) :=
  reindex E _ (CMInert.complete_allZ (j + 1 + 1) E) ((ring (j + 1 + 1)).mul x0) ((ring (j + 1 + 1)).mul (pw (ring (j + 1 + 1)) x0 (j + 1)))
    (fun x => by rw [← (ring (j + 1 + 1)).mul_assoc, inv_exists (j + 1) hpr x0 hx0, (ring (j + 1 + 1)).one_mul])
    (fun y => by rw [← (ring (j + 1 + 1)).mul_assoc, (ring (j + 1 + 1)).mul_comm x0, inv_exists (j + 1) hpr x0 hx0, (ring (j + 1 + 1)).one_mul]) F

theorem shift1 (G : Zp (j + 1 + 1) → S) : sumK E (fun y => G ((ring (j + 1 + 1)).add (ring (j + 1 + 1)).one y)) (LL j) = sumK E G (LL j) :=
  reindex E _ (CMInert.complete_allZ (j + 1 + 1) E) (fun y => (ring (j + 1 + 1)).add (ring (j + 1 + 1)).one y) (fun y => (ring (j + 1 + 1)).add y ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one))
    (fun x => by lib_ring) (fun y => by lib_ring) G

/-- **c ≠ 0: Σ_a ψ(a) ψ(c − a) = ψ(c)² Jψ.** -/
theorem S_ne (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1) (ψ : Zp (j + 1 + 1) → S) (hm : ∀ x y, ψ ((ring (j + 1 + 1)).mul x y) = E.mul (ψ x) (ψ y)) (c : Zp (j + 1 + 1)) (hc : c ≠ (ring (j + 1 + 1)).zero) :
    sumK E (fun a => E.mul (ψ a) (ψ ((ring (j + 1 + 1)).add c ((ring (j + 1 + 1)).neg a)))) (LL j) = E.mul (E.mul (ψ c) (ψ c)) (Jp E j ψ) := by
  rw [← sum_scale E j hpr _ c hc]
  unfold Jp; rw [mul_sumK]
  exact sumK_ext E _ _ (fun t => by
    rw [show (ring (j + 1 + 1)).add c ((ring (j + 1 + 1)).neg ((ring (j + 1 + 1)).mul c t)) = (ring (j + 1 + 1)).mul c ((ring (j + 1 + 1)).add (ring (j + 1 + 1)).one ((ring (j + 1 + 1)).neg t)) by lib_ring, hm, hm]
    lib_ring) _

/-- **Σ_a ψ(a) ψ(−a) = ψ(−1) Σ_a ψ(a)².** -/
theorem S_zero (ψ : Zp (j + 1 + 1) → S) (hm : ∀ x y, ψ ((ring (j + 1 + 1)).mul x y) = E.mul (ψ x) (ψ y)) : sumK E (fun a => E.mul (ψ a) (ψ ((ring (j + 1 + 1)).add (ring (j + 1 + 1)).zero ((ring (j + 1 + 1)).neg a)))) (LL j) = E.mul (ψ ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)) (sumK E (fun a => E.mul (ψ a) (ψ a)) (LL j)) := by
  rw [mul_sumK]
  exact sumK_ext E _ _ (fun a => by
    rw [show (ring (j + 1 + 1)).add (ring (j + 1 + 1)).zero ((ring (j + 1 + 1)).neg a) = (ring (j + 1 + 1)).mul ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one) a by lib_ring, hm]; lib_ring) _

theorem delta_sum1 : sumK E (fun b => delta E b (ring (j + 1 + 1)).zero) (LL j) = E.one := CMInert.complete_allZ (j + 1 + 1) E (ring (j + 1 + 1)).zero

theorem neg_delta_sum : sumK E (fun b => E.neg (delta E b (ring (j + 1 + 1)).zero)) (LL j) = E.neg E.one := by
  have e : sumK E (fun b => E.neg (delta E b (ring (j + 1 + 1)).zero)) (LL j) = E.mul (E.neg E.one) (sumK E (fun b => delta E b (ring (j + 1 + 1)).zero) (LL j)) := by
    rw [mul_sumK]; exact sumK_ext E _ _ (fun b => by lib_ring) _
  rw [e, delta_sum1]; lib_ring

/-- **c ≠ 0: Σ_b ψ(c + b) ψ(ι b) = −1.** -/
theorem D_ne (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1) (ψ : Zp (j + 1 + 1) → S) (hm : ∀ x y, ψ ((ring (j + 1 + 1)).mul x y) = E.mul (ψ x) (ψ y)) (h1 : ψ (ring (j + 1 + 1)).one = E.one) (h0 : ψ (ring (j + 1 + 1)).zero = E.zero) (hs : sumK E ψ (LL j) = E.zero)
    (c : Zp (j + 1 + 1)) (hc : c ≠ (ring (j + 1 + 1)).zero) :
    sumK E (fun b => E.mul (ψ ((ring (j + 1 + 1)).add c b)) (ψ (iv j b))) (LL j) = E.neg E.one := by
  have pt : ∀ b, E.mul (ψ ((ring (j + 1 + 1)).add c b)) (ψ (iv j b)) = E.add (ψ ((ring (j + 1 + 1)).add (ring (j + 1 + 1)).one ((ring (j + 1 + 1)).mul c (iv j b)))) (E.neg (delta E b (ring (j + 1 + 1)).zero)) := fun b => by
    by_cases hb : b = (ring (j + 1 + 1)).zero
    · rw [hb, iv_zero, mul_zero, h0, show (ring (j + 1 + 1)).add (ring (j + 1 + 1)).one (ring (j + 1 + 1)).zero = (ring (j + 1 + 1)).one by lib_ring, h1]
      unfold delta; rw [ite_pos' _ _ rfl]; lib_ring
    · rw [← hm]
      unfold delta; rw [ite_neg' _ _ hb]
      rw [show (ring (j + 1 + 1)).mul ((ring (j + 1 + 1)).add c b) (iv j b) = (ring (j + 1 + 1)).add ((ring (j + 1 + 1)).mul (iv j b) b) ((ring (j + 1 + 1)).mul c (iv j b)) by lib_ring, iv_mul j hpr b hb]
      lib_ring
  rw [sumK_ext E _ _ pt, sumK_add, neg_delta_sum]
  have hc' : (ring (j + 1 + 1)).mul (iv j c) c = (ring (j + 1 + 1)).one := iv_mul j hpr c hc
  have hre := reindex E _ (CMInert.complete_allZ (j + 1 + 1) E) (fun b => (ring (j + 1 + 1)).mul c (iv j b)) (fun y => iv j ((ring (j + 1 + 1)).mul (iv j c) y))
    (fun x => by rw [← (ring (j + 1 + 1)).mul_assoc, hc', (ring (j + 1 + 1)).one_mul, iv_iv j hpr])
    (fun y => by rw [iv_iv j hpr, ← (ring (j + 1 + 1)).mul_assoc, (ring (j + 1 + 1)).mul_comm c, hc', (ring (j + 1 + 1)).one_mul]) (fun y => ψ ((ring (j + 1 + 1)).add (ring (j + 1 + 1)).one y))
  have h2 : sumK E (fun b => ψ ((ring (j + 1 + 1)).add (ring (j + 1 + 1)).one ((ring (j + 1 + 1)).mul c (iv j b)))) (LL j) = E.zero :=
    hre.trans ((shift1 E j ψ).trans hs)
  rw [h2]; lib_ring

/-- **Σ_b ψ(b) ψ(ι b) = Pp − 1.** -/
theorem D_zero (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1) (ψ : Zp (j + 1 + 1) → S) (hm : ∀ x y, ψ ((ring (j + 1 + 1)).mul x y) = E.mul (ψ x) (ψ y)) (h1 : ψ (ring (j + 1 + 1)).one = E.one) (h0 : ψ (ring (j + 1 + 1)).zero = E.zero) :
    sumK E (fun b => E.mul (ψ b) (ψ (iv j b))) (LL j) = E.add (Pp E j) (E.neg E.one) := by
  have pt : ∀ b, E.mul (ψ b) (ψ (iv j b)) = E.add E.one (E.neg (delta E b (ring (j + 1 + 1)).zero)) := fun b => by
    by_cases hb : b = (ring (j + 1 + 1)).zero
    · rw [hb, h0]; unfold delta; rw [ite_pos' _ _ rfl, zero_mul']; lib_ring
    · rw [← hm, (ring (j + 1 + 1)).mul_comm, iv_mul j hpr b hb, h1]; unfold delta; rw [ite_neg' _ _ hb]; lib_ring
  rw [sumK_ext E _ _ pt, sumK_add, neg_delta_sum]
  rfl

def Gv (ψ : Zp (j + 1 + 1) → S) : V S ((j + 1 + 1) + 1) := tb (j + 1 + 1) ψ
def Nv : V S ((j + 1 + 1) + 1) := tb (j + 1 + 1) (fun _ => E.one)
def Xv : V S ((j + 1 + 1) + 1) := gadd E (j + 1 + 1) (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (Pp E j)) (gneg E (j + 1 + 1) (Nv E j))

theorem gt_X (c : Zp (j + 1 + 1)) : gt E (j + 1 + 1) (Xv E j) c = E.add (E.mul (Pp E j) (delta E c (ring (j + 1 + 1)).zero)) (E.neg E.one) := by
  unfold Xv gadd gneg Nv
  rw [gt_tb, gt_mono, gt_tb, gt_tb]

/-- **(G_ψ ⋆ G_ψ')(c) = ψ'(−1) Σ_b ψ(c + b) ψ'(b)** for multiplicative ψ'. -/
theorem conv_D (ψ ψ' : Zp (j + 1 + 1) → S) (hm' : ∀ x y, ψ' ((ring (j + 1 + 1)).mul x y) = E.mul (ψ' x) (ψ' y)) (c : Zp (j + 1 + 1)) :
    gt E (j + 1 + 1) (gmul E (j + 1 + 1) (Gv j ψ) (Gv j ψ')) c = E.mul (ψ' ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)) (sumK E (fun b => E.mul (ψ ((ring (j + 1 + 1)).add c b)) (ψ' b)) (LL j)) := by
  rw [gt_mul]
  have e1 : sumK E (fun a => E.mul (gt E (j + 1 + 1) (Gv j ψ) a) (gt E (j + 1 + 1) (Gv j ψ') ((ring (j + 1 + 1)).add c ((ring (j + 1 + 1)).neg a)))) (GroupRing.L (j + 1 + 1))
      = sumK E (fun a => E.mul (ψ a) (ψ' ((ring (j + 1 + 1)).add c ((ring (j + 1 + 1)).neg a)))) (GroupRing.L (j + 1 + 1)) :=
    sumK_ext E _ _ (fun a => by unfold Gv; rw [gt_tb, gt_tb]) _
  rw [e1, mul_sumK]
  refine (GroupRing.shift E (j + 1 + 1) (fun a => E.mul (ψ a) (ψ' ((ring (j + 1 + 1)).add c ((ring (j + 1 + 1)).neg a)))) c).symm.trans ?_
  exact sumK_ext E _ _ (fun b => by
    show E.mul (ψ ((ring (j + 1 + 1)).add b c)) (ψ' ((ring (j + 1 + 1)).add c ((ring (j + 1 + 1)).neg ((ring (j + 1 + 1)).add b c)))) = _
    rw [show (ring (j + 1 + 1)).add c ((ring (j + 1 + 1)).neg ((ring (j + 1 + 1)).add b c)) = (ring (j + 1 + 1)).mul ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one) b by lib_ring, hm', (ring (j + 1 + 1)).add_comm b c]
    lib_ring) _

theorem NN : gmul E (j + 1 + 1) (Nv E j) (Nv E j) = gmul E (j + 1 + 1) (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (Pp E j)) (Nv E j) :=
  ext E (j + 1 + 1) _ _ (fun c => by
    rw [gt_mul, gt_mul]
    have e : sumK E (fun a => E.mul (gt E (j + 1 + 1) (Nv E j) a) (gt E (j + 1 + 1) (Nv E j) ((ring (j + 1 + 1)).add c ((ring (j + 1 + 1)).neg a)))) (GroupRing.L (j + 1 + 1)) = Pp E j :=
      sumK_ext E _ _ (fun a => by unfold Nv; rw [gt_tb, gt_tb]; exact E.one_mul _) _
    rw [e]
    have e2 : sumK E (fun a => E.mul (gt E (j + 1 + 1) (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (Pp E j)) a) (gt E (j + 1 + 1) (Nv E j) ((ring (j + 1 + 1)).add c ((ring (j + 1 + 1)).neg a)))) (GroupRing.L (j + 1 + 1))
        = sumK E (fun a => E.mul (delta E a (ring (j + 1 + 1)).zero) (Pp E j)) (GroupRing.L (j + 1 + 1)) :=
      sumK_ext E _ _ (fun a => by unfold Nv; rw [gt_mono, gt_tb]; lib_ring) _
    rw [e2]
    exact (pick E _ (CMInert.complete_allZ (j + 1 + 1) E) (fun _ => Pp E j) (ring (j + 1 + 1)).zero).symm)

theorem XX : gmul E (j + 1 + 1) (Xv E j) (Xv E j) = gmul E (j + 1 + 1) (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (Pp E j)) (Xv E j) := by
  have hN' : (gring E (j + 1 + 1)).mul (Nv E j) (Nv E j) = (gring E (j + 1 + 1)).mul (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (Pp E j)) (Nv E j) := NN E j
  show (gring E (j + 1 + 1)).mul ((gring E (j + 1 + 1)).add (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (Pp E j)) ((gring E (j + 1 + 1)).neg (Nv E j))) ((gring E (j + 1 + 1)).add (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (Pp E j)) ((gring E (j + 1 + 1)).neg (Nv E j)))
    = (gring E (j + 1 + 1)).mul (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (Pp E j)) ((gring E (j + 1 + 1)).add (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (Pp E j)) ((gring E (j + 1 + 1)).neg (Nv E j)))
  rw [show (gring E (j + 1 + 1)).mul ((gring E (j + 1 + 1)).add (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (Pp E j)) ((gring E (j + 1 + 1)).neg (Nv E j))) ((gring E (j + 1 + 1)).add (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (Pp E j)) ((gring E (j + 1 + 1)).neg (Nv E j)))
      = (gring E (j + 1 + 1)).add ((gring E (j + 1 + 1)).mul (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (Pp E j)) ((gring E (j + 1 + 1)).add (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (Pp E j)) ((gring E (j + 1 + 1)).neg (Nv E j))))
          ((gring E (j + 1 + 1)).add ((gring E (j + 1 + 1)).neg ((gring E (j + 1 + 1)).mul (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (Pp E j)) (Nv E j))) ((gring E (j + 1 + 1)).mul (Nv E j) (Nv E j))) by lib_ring, hN']
  lib_ring

end CharSumGen

#print axioms CharSumGen.iv_mul
#print axioms CharSumGen.iv_zero
#print axioms CharSumGen.iv_mulmul
#print axioms CharSumGen.iv_iv
#print axioms CharSumGen.sum_scale
#print axioms CharSumGen.shift1
#print axioms CharSumGen.S_ne
#print axioms CharSumGen.S_zero
#print axioms CharSumGen.delta_sum1
#print axioms CharSumGen.neg_delta_sum
#print axioms CharSumGen.D_ne
#print axioms CharSumGen.D_zero
#print axioms CharSumGen.gt_X
#print axioms CharSumGen.conv_D
#print axioms CharSumGen.NN
#print axioms CharSumGen.XX
