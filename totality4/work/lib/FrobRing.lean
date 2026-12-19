/-
  lib/FrobRing.lean — T46 shared library: rings with a Frobenius lift and exact division by p, and their polynomial rings.
    frob_add_div      (a + b)^p ≡ a^p + b^p  (mod p) in every commutative ring
    div_hm            homomorphisms preserve divisibility by p^m
    FR k K            p = k + 2: an endomorphism σ of K with σ(a) ≡ a^p (mod p) for all a, and a map dq with dq(p a) = a
    fr_nzd            p is not a zero divisor in such a ring
    polyFR            if K has this structure, so has K[X], with σ(X) = X^p
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RingHm
import lib.DworkStep

namespace LibFrobRing
open DetChain LibRing LibSum LibBinom LibZp LibFermat LibPoly LibPolyCRing LibCfMul LibPolyEv LibPolyNorm LibSylvScal LibSylvRes LibFrobLift LibRingHm

section Gen
variable {R : Type} (K : CRing R)

theorem div_one (q t : R) : Div K q 1 (K.mul q t) := ⟨t, by show _ = K.mul (K.mul K.one q) t; lib_ring⟩

theorem frob_add_div (k : Nat) (hp : Prime1 (k + 1)) (a b : R) :
    Div K (castN K (k + 2)) 1 (sub K (pw K (K.add a b) (k + 2)) (K.add (pw K a (k + 2)) (pw K b (k + 2)))) := by
  rw [binom K a b (k + 2), show k + 2 + 1 = 1 + (k + 2) by lib_nat, sum_rng_add, sum_rng_one, sum_rng_succ (toSemi K) _ (k + 1)]
  have h0 : T K a b (k + 2) 0 = pw K b (k + 2) := by
    show K.mul (castN K (C (k + 2) 0)) (K.mul K.one (pw K b ((k + 2) - 0))) = pw K b (k + 2)
    rw [C_zero_right]
    show K.mul (K.add K.one K.zero) (K.mul K.one (pw K b (k + 2))) = pw K b (k + 2)
    lib_ring
  have hk : T K a b (k + 2) (1 + (k + 1)) = pw K a (k + 2) := by
    show K.mul (castN K (C (k + 2) (1 + (k + 1)))) (K.mul (pw K a (1 + (k + 1))) (pw K b ((k + 2) - (1 + (k + 1))))) = pw K a (k + 2)
    rw [show 1 + (k + 1) = k + 2 by lib_nat, C_self, show (k + 2) - (k + 2) = 0 from sub_add_self (k + 2) 0]
    show K.mul (K.add K.one K.zero) (K.mul (pw K a (k + 2)) K.one) = pw K a (k + 2)
    lib_ring
  have hmid : Div K (castN K (k + 2)) 1 (sum (toSemi K) (fun j => T K a b (k + 2) (1 + j)) (rng (k + 1))) := by
    refine div_sum_rng K _ 1 _ (k + 1) (fun j hj => ?_)
    obtain ⟨e, he⟩ := prime_dvd_C (k + 1) hp j hj
    show Div K _ 1 (K.mul (castN K (C (k + 2) (1 + j))) _)
    rw [show 1 + j = j + 1 by lib_nat, he, LibFrob.castN_mul]
    exact div_mul K _ 1 (div_one K _ _) _
  obtain ⟨u, hu⟩ := hmid
  refine ⟨u, ?_⟩
  rw [h0, hk]
  show sub K (K.add (pw K b (k + 2)) (K.add (sum (toSemi K) (fun j => T K a b (k + 2) (1 + j)) (rng (k + 1))) (pw K a (k + 2)))) _ = _
  rw [← hu]; unfold sub; lib_ring

theorem div_hm {S : Type} {L : CRing S} (φ : Hm K L) (p m : Nat) (x : R) (h : Div K (castN K p) m x) : Div L (castN L p) m (φ.f x) := by
  obtain ⟨t, ht⟩ := h
  exact ⟨φ.f t, by rw [ht, φ.mul, hm_pw, hm_castN]⟩

end Gen

/-- A Frobenius lift σ and exact division by p = k + 2. -/
structure FR (k : Nat) {R : Type} (K : CRing R) where
  σ : Hm K K
  lift : ∀ a, Div K (castN K (k + 2)) 1 (sub K (σ.f a) (pw K a (k + 2)))
  dq : R → R
  dq_mul : ∀ a, dq (K.mul (castN K (k + 2)) a) = a

theorem dq_zero {k : Nat} {R : Type} {K : CRing R} (F : FR k K) : F.dq K.zero = K.zero := by
  have h := F.dq_mul K.zero
  rw [show K.mul (castN K (k + 2)) K.zero = K.zero by lib_ring] at h
  exact h

theorem fr_nzd {k : Nat} {R : Type} {K : CRing R} (F : FR k K) (a : R) (h : K.mul (castN K (k + 2)) a = K.zero) : a = K.zero := by
  rw [← F.dq_mul a, h, dq_zero]

section Pol
variable {R : Type} [DecidableEq R] {K : CRing R} {k : Nat} (hp : Prime1 (k + 1)) (F : FR k K)

/-- σ on K[X]: coefficients by σ, X ↦ X^p. -/
def sigP : Hm (polyR K) (polyR K) := evH (hcomp (cH K) F.σ) (pw (polyR K) (Xp K) (k + 2))

include hp in
theorem sigP_list : ∀ l : List R, Div (polyR K) (castN (polyR K) (k + 2)) 1 (sub (polyR K) ((sigP F).f (emb K l)) (pw (polyR K) (emb K l) (k + 2)))
  | [] => by
    have e : sub (polyR K) ((sigP F).f (emb K [])) (pw (polyR K) (emb K []) (k + 2)) = (polyR K).zero := by
      show (polyR K).add (polyR K).zero ((polyR K).neg ((polyR K).mul (pw (polyR K) (polyR K).zero (k + 1)) (polyR K).zero)) = _
      generalize pw (polyR K) (polyR K).zero (k + 1) = u; lib_ring
    rw [e]; exact div_zero _ _ _
  | c :: l => by
    obtain ⟨t, ht⟩ := sigP_list l
    obtain ⟨s, hs⟩ := div_hm K (cH K) (k + 2) 1 _ (F.lift c)
    obtain ⟨u, hu⟩ := frob_add_div (polyR K) k hp (Cp K c) ((polyR K).mul (Xp K) (emb K l))
    have ec : (cH K).f (sub K (F.σ.f c) (pw K c (k + 2))) = sub (polyR K) (Cp K (F.σ.f c)) (pw (polyR K) (Cp K c) (k + 2)) := by
      show (cH K).f (K.add _ (K.neg _)) = _
      rw [(cH K).add, hm_neg, hm_pw]; rfl
    rw [ec] at hs
    rw [LibPtFactor.emb_cons, (sigP F).add, (sigP F).mul]
    have e1 : (sigP F).f (Cp K c) = Cp K (F.σ.f c) := evH_C _ _ _
    have e2 : (sigP F).f (Xp K) = pw (polyR K) (Xp K) (k + 2) := evH_X _ _
    rw [e1, e2]
    rw [LibEuler.mul_pw_r] at hu
    refine ⟨(polyR K).add ((polyR K).add s ((polyR K).mul (pw (polyR K) (Xp K) (k + 2)) t)) ((polyR K).neg u), ?_⟩
    generalize pw (polyR K) ((polyR K).add (Cp K c) ((polyR K).mul (Xp K) (emb K l))) (k + 2) = A at hu ⊢
    generalize pw (polyR K) (Cp K c) (k + 2) = B at hu hs ⊢
    generalize pw (polyR K) (emb K l) (k + 2) = D at hu ht ⊢
    generalize pw (polyR K) (Xp K) (k + 2) = E at hu ⊢
    generalize (sigP F).f (emb K l) = G at ht ⊢
    generalize Cp K (F.σ.f c) = H at hs ⊢
    generalize pw (polyR K) (castN (polyR K) (k + 2)) 1 = Q at hu hs ht ⊢
    have z : sub (polyR K) ((polyR K).add H ((polyR K).mul E G)) A
        = (polyR K).add ((polyR K).add (sub (polyR K) H B) ((polyR K).mul E (sub (polyR K) G D))) ((polyR K).neg (sub (polyR K) A ((polyR K).add B ((polyR K).mul E D)))) := by
      unfold sub; lib_ring
    rw [z, hs, ht, hu]; lib_ring

theorem dqP_mul (f : Pt K) : emb K (((polyR K).mul (castN (polyR K) (k + 2)) f).1.map F.dq) = f := by
  rw [LibPtFrob.castN_polyR]
  have e : (polyR K).mul (Cp K (castN K (k + 2))) f = emb K (mulC K (castN K (k + 2)) f.1) := by
    rw [emb_mulC, LibPtDomain.emb_self]; rfl
  rw [e]
  refine (emb_ext K _ f.1 (fun j => ?_)).trans (LibPtDomain.emb_self K f)
  rw [LibResMap.cf_map K K F.dq (dq_zero F), val_emb, cf_mulC, F.dq_mul]

/-- **The polynomial ring over a ring with Frobenius lift.** -/
def polyFR : FR k (polyR K) where
  σ := sigP F
  lift f := by rw [← LibPtDomain.emb_self K f]; exact sigP_list hp F f.1
  dq f := emb K (f.1.map F.dq)
  dq_mul := dqP_mul F

end Pol
end LibFrobRing

#print axioms LibFrobRing.div_one
#print axioms LibFrobRing.frob_add_div
#print axioms LibFrobRing.div_hm
#print axioms LibFrobRing.dq_zero
#print axioms LibFrobRing.fr_nzd
#print axioms LibFrobRing.sigP
#print axioms LibFrobRing.sigP_list
#print axioms LibFrobRing.dqP_mul
#print axioms LibFrobRing.polyFR
