/-
  ns/CNParam.lean — T37 goal NS-CN1c-9e4j (3n) (the grid size can be chosen): for a box radius rho >= 1 (a natural
  number), constants D, w >= 0 and a tolerance eps > 0 there is N such that with h = 1/(N+1)
    D h <= rho,   w (D h) rho <= 1,   w (D h)^2 <= eps.
  These are the size conditions of ns/CNHalfIn.cn_step_half_in for L = D h (D = C + 4 with Lq = C h).
    cast_ne       (N+1)·1 is not zero
    one_sub_iv    1 - W/(N+1) >= 0 when W <= N
    iv_le_one     1/(N+1) <= 1
    choose_at     the statement for any k above W
    choose        the statement
    arch_w, kW, choose_w   the same with the explicit k = |num W| (no existential, for a run built by recursion)
  Lean 4 core plus ns/RatArch, ns/ScaleBack, hodge/NegKernel. Proofs by hand.
-/
import ns.RatArch
import ns.ScaleBack
import hodge.NegKernel

namespace CNParam
open LibRat LibRing NSChain RatModel

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem cast_ne (k : Nat) : castN ratR (k + 1) ≠ zeroQ := fun h => by
  have h' : A ratR.one (castN ratR k) = ratR.zero := h
  have e : N ratR.one = castN ratR k := by
    calc N ratR.one = A (N ratR.one) (A ratR.one (castN ratR k)) := by rw [h']; lib_ring
      _ = castN ratR k := by lib_ring
  have hn : ratPos.nn (N ratR.one) := by rw [e]; exact RatModel.nn_cast ratR ratCone k
  have h1 := rat_antisymm ratR.one ex_one_nn hn
  have e1 : (ratR.one).num = 1 := rfl
  have e0 : (ratR.zero).num = 0 := rfl
  have h2 := congrArg Q.num h1
  rw [e1, e0] at h2
  exact Int.noConfusion h2 (fun h3 => Nat.noConfusion h3)

theorem inv_one (k : Nat) : M (castN ratR (k + 1)) (invQ (castN ratR (k + 1))) = ratR.one :=
  mul_invQ _ (cast_ne k)

theorem iv_nn (k : Nat) : ratPos.nn (invQ (castN ratR (k + 1))) :=
  ScaleBack.nn_inv' _ (RatModel.nn_cast ratR ratCone (k + 1))

/-- 1 - W/(N+1) >= 0 when N = W + d with d >= 0. -/
theorem one_sub_iv (W d : Q) (k : Nat) (hd : ratPos.nn d) (hk : A W d = castN ratR k) :
    ratPos.nn (A ratR.one (N (M W (invQ (castN ratR (k + 1)))))) := by
  have e : A ratR.one (N (M W (invQ (castN ratR (k + 1)))))
      = A (M (castN ratR (k + 1)) (invQ (castN ratR (k + 1)))) (N (M W (invQ (castN ratR (k + 1))))) := by
    rw [inv_one k]
  rw [e]
  show ratPos.nn (A (M (A ratR.one (castN ratR k)) (invQ (castN ratR (k + 1))))
    (N (M W (invQ (castN ratR (k + 1))))))
  rw [← hk]
  have e2 : A (M (A ratR.one (A W d)) (invQ (castN ratR (k + 1)))) (N (M W (invQ (castN ratR (k + 1)))))
      = M (A ratR.one d) (invQ (castN ratR (k + 1))) := by
    generalize invQ (castN ratR (k + 1)) = v
    lib_ring
  rw [e2]
  exact ratPos.nn_mul _ _ (ratPos.nn_add _ _ ex_one_nn hd) (iv_nn k)

/-- 1/(N+1) <= 1. -/
theorem iv_le_one (k : Nat) : ratPos.nn (A ratR.one (N (invQ (castN ratR (k + 1))))) := by
  have e : A ratR.one (N (invQ (castN ratR (k + 1))))
      = A (M (castN ratR (k + 1)) (invQ (castN ratR (k + 1)))) (N (invQ (castN ratR (k + 1)))) := by
    rw [inv_one k]
  rw [e]
  show ratPos.nn (A (M (A ratR.one (castN ratR k)) (invQ (castN ratR (k + 1))))
    (N (invQ (castN ratR (k + 1)))))
  have e2 : A (M (A ratR.one (castN ratR k)) (invQ (castN ratR (k + 1)))) (N (invQ (castN ratR (k + 1))))
      = M (castN ratR k) (invQ (castN ratR (k + 1))) := by
    generalize invQ (castN ratR (k + 1)) = v
    lib_ring
  rw [e2]
  exact ratPos.nn_mul _ _ (RatModel.nn_cast ratR ratCone k) (iv_nn k)

/-- **The grid size can be chosen.** -/
theorem choose_at (ρ : Nat) (hρ : 1 ≤ ρ) (D ε w : Q) (hw : ratPos.nn w) (hD : ratPos.nn D) (hε : ratPos.nn ε)
    (hε0 : ε ≠ zeroQ) (k : Nat) (d : Q) (hd : ratPos.nn d)
    (hk : A (A (A (M (w) (M D (castN ratR ρ))) D) (M (w) (M (M D D) (invQ ε)))) d = castN ratR k) :
      ratPos.nn (A (castN ratR ρ) (N (M D (invQ (castN ratR (k + 1)))))) ∧
      ratPos.nn (A ratR.one (N (M (w) (M (M D (invQ (castN ratR (k + 1)))) (castN ratR ρ))))) ∧
      ratPos.nn (A ε (N (M (w)
        (M (M D (invQ (castN ratR (k + 1)))) (M D (invQ (castN ratR (k + 1)))))))) := by
  have h4n := hw
  have hρn := RatModel.nn_cast ratR ratCone ρ
  have hie := ScaleBack.nn_inv' ε hε
  have hee : M ε (invQ ε) = ratR.one := mul_invQ ε hε0
  have hW1 : ratPos.nn (M (w) (M D (castN ratR ρ))) :=
    ratPos.nn_mul _ _ h4n (ratPos.nn_mul _ _ hD hρn)
  have hW3 : ratPos.nn (M (w) (M (M D D) (invQ ε))) :=
    ratPos.nn_mul _ _ h4n (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hD hD) hie)
  have h1 := one_sub_iv _ d k hd hk
  have hv := iv_nn k
  refine ⟨?_, ?_, ?_⟩
  · -- rho - D v = (rho - 1) + (1 - W v) + (w D rho) v + (w D^2/eps) v
    obtain ⟨r, hr⟩ := NegKernel.le_ex hρ
    have er : castN ratR ρ = A ratR.one (A (castN ratR r) ratR.zero) := by
      rw [hr, RatModel.cast_add ratR 1 r]
      show A (A ratR.one ratR.zero) (castN ratR r) = _
      lib_ring
    generalize invQ (castN ratR (k + 1)) = v at h1 hv ⊢
    have e : A (castN ratR ρ) (N (M D v))
        = A (A (A (A (castN ratR ρ) (N ratR.one))
            (A ratR.one (N (M (A (A (M (w) (M D (castN ratR ρ))) D)
              (M (w) (M (M D D) (invQ ε)))) v))))
          (M (M (w) (M D (castN ratR ρ))) v))
          (M (M (w) (M (M D D) (invQ ε))) v) := by lib_ring
    rw [e]
    have hr1 : ratPos.nn (A (castN ratR ρ) (N ratR.one)) := by
      rw [er]
      have e3 : A (A ratR.one (A (castN ratR r) ratR.zero)) (N ratR.one) = castN ratR r := by lib_ring
      rw [e3]
      exact RatModel.nn_cast ratR ratCone r
    exact ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ hr1 h1) (ratPos.nn_mul _ _ hW1 hv))
      (ratPos.nn_mul _ _ hW3 hv)
  · generalize invQ (castN ratR (k + 1)) = v at h1 hv ⊢
    have e : A ratR.one (N (M (w) (M (M D v) (castN ratR ρ))))
        = A (A (A ratR.one (N (M (A (A (M (w) (M D (castN ratR ρ))) D)
              (M (w) (M (M D D) (invQ ε)))) v))) (M D v))
          (M (M (w) (M (M D D) (invQ ε))) v) := by lib_ring
    rw [e]
    exact ratPos.nn_add _ _ (ratPos.nn_add _ _ h1 (ratPos.nn_mul _ _ hD hv)) (ratPos.nn_mul _ _ hW3 hv)
  · have h2 := iv_le_one k
    generalize invQ (castN ratR (k + 1)) = v at h1 h2 hv ⊢
    generalize invQ ε = ie at hie hee hW3 h1 ⊢
    have e : A ε (N (M (w) (M (M D v) (M D v))))
        = A (A (M ε (A ratR.one (N (M (A (A (M (w) (M D (castN ratR ρ))) D)
              (M (w) (M (M D D) ie))) v))))
            (M ε (M (A (M (w) (M D (castN ratR ρ))) D) v)))
          (M (M (w) (M (M D D) v)) (A (M ε ie) (N v))) := by lib_ring
    rw [e, hee]
    exact ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hε h1)
      (ratPos.nn_mul _ _ hε (ratPos.nn_mul _ _ (ratPos.nn_add _ _ hW1 hD) hv)))
      (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ h4n (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hD hD) hv)) h2)


theorem choose (ρ : Nat) (hρ : 1 ≤ ρ) (D ε w : Q) (hw : ratPos.nn w) (hD : ratPos.nn D) (hε : ratPos.nn ε)
    (hε0 : ε ≠ zeroQ) :
    ∃ k : Nat,
      ratPos.nn (A (castN ratR ρ) (N (M D (invQ (castN ratR (k + 1)))))) ∧
      ratPos.nn (A ratR.one (N (M (w) (M (M D (invQ (castN ratR (k + 1)))) (castN ratR ρ))))) ∧
      ratPos.nn (A ε (N (M (w)
        (M (M D (invQ (castN ratR (k + 1)))) (M D (invQ (castN ratR (k + 1)))))))) := by
  obtain ⟨k, d, hd, hk⟩ := RatArch.rat_arch (A (A (M (w) (M D (castN ratR ρ))) D) (M (w) (M (M D D) (invQ ε))))
  exact ⟨k, choose_at ρ hρ D ε w hw hD hε hε0 k d hd hk⟩

section
open DetChain NSChain DyadicSmallGlobal LibCS LibGron LibCauchy RealBridge RealArch LibInt

/-- **The Archimedean bound with its explicit witness |num x|.** -/
theorem arch_w (x : Q) : ∃ d, ratPos.nn d ∧ A x d = castN ratR (absN x.num) := by
  refine ⟨ratR.add (castN ratR (absN x.num)) (ratR.neg x), ?_, by lib_ring⟩
  show NN (addQ (castN ratR (absN x.num)) (negQ x))
  have hx : negQ x = negQ (normQ x.num x.den x.den_pos) := congrArg negQ (self_norm x)
  rw [RatArch.cast_q, hx, neg_n, add_nn]
  exact nn_normQ _ (RatArch.nn_of (absN x.num) x.num x.den x.den_pos rfl)

end

/-- The explicit grid size: k = |num W|. -/
def kW (ρ : Nat) (D ε w : Q) : Nat := absN ((A (A (M (w) (M D (castN ratR ρ))) D) (M (w) (M (M D D) (invQ ε))))).num

/-- **choose with the explicit k = kW.** -/
theorem choose_w (ρ : Nat) (hρ : 1 ≤ ρ) (D ε w : Q) (hw : ratPos.nn w) (hD : ratPos.nn D) (hε : ratPos.nn ε)
    (hε0 : ε ≠ zeroQ) :
      ratPos.nn (A (castN ratR ρ) (N (M D (invQ (castN ratR (kW ρ D ε w + 1)))))) ∧
      ratPos.nn (A ratR.one (N (M (w) (M (M D (invQ (castN ratR (kW ρ D ε w + 1)))) (castN ratR ρ))))) ∧
      ratPos.nn (A ε (N (M (w)
        (M (M D (invQ (castN ratR (kW ρ D ε w + 1)))) (M D (invQ (castN ratR (kW ρ D ε w + 1)))))))) := by
  obtain ⟨d, hd, hk⟩ := arch_w (A (A (M (w) (M D (castN ratR ρ))) D) (M (w) (M (M D D) (invQ ε))))
  exact choose_at ρ hρ D ε w hw hD hε hε0 _ d hd hk

end CNParam

#print axioms CNParam.cast_ne
#print axioms CNParam.inv_one
#print axioms CNParam.iv_nn
#print axioms CNParam.one_sub_iv
#print axioms CNParam.iv_le_one
#print axioms CNParam.choose_at
#print axioms CNParam.choose
#print axioms CNParam.arch_w
#print axioms CNParam.kW
#print axioms CNParam.choose_w
