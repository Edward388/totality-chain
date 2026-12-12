/-
  lib/TlatUp.lean — T46 shared library: the operator U_p f(ω) = Σ_{b<p} f(U_(1,b,p) ω) on lattice functions, and its
  invariance under Gamma_0(N) when p | N (the operator of new/oldform theory at primes dividing the level).
  For γ = [[a, b0], [c, d]] ∈ Gamma_0(N), p | N: ad ≡ 1 mod p, and U_(1,b,p) γ = γ' U_(1,b',p) with γ' ∈ Gamma_0(N)
  exactly when p | b0 + b d − a b'; b ↦ b' is a bijection of {0, …, p−1} (b' ≡ d(b0 + b d), b ≡ a(a b' − b0) mod p).
    Up                      the operator
    up_move, det_move, g0_move    the matrix identity and γ' ∈ Gamma_0(N)
    count_b, count_b'       each b has one partner b', each b' one partner b
    up_G0                   p | N, f Gamma_0(N)-invariant ⇒ U_p f Gamma_0(N)-invariant
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatG0

namespace LibTlatUp
open DetChain LibRing LibHamSplit LibSL2Z LibSum LibSemi LibLegSum LibRelSum LibHeckeSum LibHeckeLattice LibGamma0
  LibHeckeAct

/-- The relation b ~ b': p | b0 + b d − a b'. -/
def rU (q : Nat) (a b0 d : Int) (b b' : Nat) : Bool :=
  LibIntDvdB.idvB (q + 2) (Z.add (Z.add b0 (Z.mul (b : Int) d)) (Z.neg (Z.mul a (b' : Int))))

theorem up_move (q : Nat) (a b0 c d t : Int) (b b' : Nat)
    (ht : Z.add (Z.add b0 (Z.mul (b : Int) d)) (Z.neg (Z.mul (Z.add a (Z.mul (b : Int) c)) (b' : Int))) = Z.mul ((q + 2 : Nat) : Int) t) :
    mmul Z (U 1 b (q + 2)) ⟨a, b0, c, d⟩
      = mmul Z ⟨Z.add a (Z.mul (b : Int) c), t, Z.mul ((q + 2 : Nat) : Int) c, Z.add d (Z.neg (Z.mul c (b' : Int)))⟩ (U 1 b' (q + 2)) := by
  apply m2_ext
  · show Z.add (Z.mul Z.one a) (Z.mul (b : Int) c) = Z.add (Z.mul (Z.add a (Z.mul (b : Int) c)) Z.one) (Z.mul t Z.zero); lib_ring
  · show Z.add (Z.mul Z.one b0) (Z.mul (b : Int) d) = Z.add (Z.mul (Z.add a (Z.mul (b : Int) c)) (b' : Int)) (Z.mul t ((q + 2 : Nat) : Int))
    calc _ = Z.add (Z.mul (Z.add a (Z.mul (b : Int) c)) (b' : Int))
          (Z.add (Z.add b0 (Z.mul (b : Int) d)) (Z.neg (Z.mul (Z.add a (Z.mul (b : Int) c)) (b' : Int)))) := by lib_ring
      _ = _ := by rw [ht]; lib_ring
  · show Z.add (Z.mul Z.zero a) (Z.mul ((q + 2 : Nat) : Int) c) = Z.add (Z.mul (Z.mul ((q + 2 : Nat) : Int) c) Z.one) (Z.mul (Z.add d (Z.neg (Z.mul c (b' : Int)))) Z.zero); lib_ring
  · show Z.add (Z.mul Z.zero b0) (Z.mul ((q + 2 : Nat) : Int) d)
      = Z.add (Z.mul (Z.mul ((q + 2 : Nat) : Int) c) (b' : Int)) (Z.mul (Z.add d (Z.neg (Z.mul c (b' : Int)))) ((q + 2 : Nat) : Int)); lib_ring

theorem det_move (q : Nat) (a b0 c d t : Int) (b b' : Nat)
    (hdet : Z.add (Z.mul a d) (Z.neg (Z.mul b0 c)) = Z.one)
    (ht : Z.add (Z.add b0 (Z.mul (b : Int) d)) (Z.neg (Z.mul (Z.add a (Z.mul (b : Int) c)) (b' : Int))) = Z.mul ((q + 2 : Nat) : Int) t) :
    det2 Z (⟨Z.add a (Z.mul (b : Int) c), t, Z.mul ((q + 2 : Nat) : Int) c, Z.add d (Z.neg (Z.mul c (b' : Int)))⟩ : M2 Int) = Z.one := by
  show Z.add (Z.mul (Z.add a (Z.mul (b : Int) c)) (Z.add d (Z.neg (Z.mul c (b' : Int))))) (Z.neg (Z.mul t (Z.mul ((q + 2 : Nat) : Int) c))) = Z.one
  calc _ = Z.add (Z.add (Z.mul (Z.add a (Z.mul (b : Int) c)) (Z.add d (Z.neg (Z.mul c (b' : Int))))) (Z.neg (Z.mul c (Z.mul ((q + 2 : Nat) : Int) t))))
        Z.zero := by lib_ring
    _ = Z.add (Z.mul a d) (Z.neg (Z.mul b0 c)) := by rw [← ht]; lib_ring
    _ = Z.one := hdet

theorem g0_move (Nl q : Nat) (a b0 c d t : Int) (b b' : Nat) (hγ : G0 Z (Nl : Int) (⟨a, b0, c, d⟩ : M2 Int))
    (ht : Z.add (Z.add b0 (Z.mul (b : Int) d)) (Z.neg (Z.mul (Z.add a (Z.mul (b : Int) c)) (b' : Int))) = Z.mul ((q + 2 : Nat) : Int) t) :
    G0 Z (Nl : Int) (⟨Z.add a (Z.mul (b : Int) c), t, Z.mul ((q + 2 : Nat) : Int) c, Z.add d (Z.neg (Z.mul c (b' : Int)))⟩ : M2 Int) := by
  refine ⟨det_move q a b0 c d t b b' hγ.1 ht, ?_⟩
  obtain ⟨k, hk⟩ := hγ.2
  exact ⟨Z.mul ((q + 2 : Nat) : Int) k, by show Z.mul ((q + 2 : Nat) : Int) c = _; rw [show c = Z.mul (Nl : Int) k from hk]; lib_ring⟩

section
variable (q : Nat) (a b0 c1 d : Int) (hdet : Z.add (Z.mul a d) (Z.neg (Z.mul b0 (Z.mul ((q + 2 : Nat) : Int) c1))) = Z.one)
variable {R : Type} (K : CSemi R)

theorem hp0 : 0 < q + 2 := Nat.succ_le_succ (Nat.zero_le (q + 1))

/-- Each b has exactly one partner b'. -/
theorem count_b (hdet : Z.add (Z.mul a d) (Z.neg (Z.mul b0 (Z.mul ((q + 2 : Nat) : Int) c1))) = Z.one) (b : Nat) :
    sum K (fun b' => indK K (rU q a b0 d b b')) (rng (q + 2)) = K.one := by
  obtain ⟨k, B', hB', hk⟩ := LibHeckeRep.red_b (Z.mul d (Z.add b0 (Z.mul (b : Int) d))) (q + 2) (hp0 q)
  have pt : ∀ b', b' ∈ rng (q + 2) → indK K (rU q a b0 d b b') = indK K (decide (b' = B')) := fun b' hb' => by
    have hb'' := LibBinom.mem_rng hb'
    cases hr : rU q a b0 d b b' with
    | true =>
      obtain ⟨s, hs⟩ := LibIntDvdB.idvB_sound _ _ hr
      have e : b' = B' := LibGamma0Coset.diff_zero (q + 2) b' B' hb'' hB'
        ⟨Z.add (Z.add (Z.neg (Z.mul d s)) (Z.neg (Z.mul (Z.mul b0 c1) (b' : Int)))) (Z.neg k), by
          rw [← hk]
          have h1 : Z.add (b' : Int) (Z.neg (Z.add (Z.mul d (Z.add b0 (Z.mul (b : Int) d))) (Z.mul k ((q + 2 : Nat) : Int))))
              = Z.add (Z.add (Z.neg (Z.mul d (Z.add (Z.add b0 (Z.mul (b : Int) d)) (Z.neg (Z.mul a (b' : Int))))))
                  (Z.mul ((q + 2 : Nat) : Int) (Z.add (Z.neg (Z.mul (Z.mul b0 c1) (b' : Int))) (Z.neg k))))
                (Z.mul (b' : Int) (Z.add Z.one (Z.neg (Z.add (Z.mul a d) (Z.neg (Z.mul b0 (Z.mul ((q + 2 : Nat) : Int) c1))))))) := by lib_ring
          exact h1.trans (by rw [hs, hdet]; lib_ring)⟩
      rw [e, decide_eq_true rfl]
    | false =>
      rw [decide_eq_false (fun e => ?_)]
      subst e
      refine absurd ?_ (LibIntDvdB.idvB_false (q + 2) (hp0 q) _ hr)
      refine ⟨Z.add (Z.neg (Z.mul (Z.add b0 (Z.mul (b : Int) d)) (Z.mul b0 c1))) (Z.neg (Z.mul a k)), ?_⟩
      rw [← hk]
      have h1 : Z.add (Z.add b0 (Z.mul (b : Int) d)) (Z.neg (Z.mul a (Z.add (Z.mul d (Z.add b0 (Z.mul (b : Int) d))) (Z.mul k ((q + 2 : Nat) : Int)))))
          = Z.add (Z.mul ((q + 2 : Nat) : Int) (Z.add (Z.neg (Z.mul (Z.add b0 (Z.mul (b : Int) d)) (Z.mul b0 c1))) (Z.neg (Z.mul a k))))
            (Z.mul (Z.add b0 (Z.mul (b : Int) d)) (Z.add Z.one (Z.neg (Z.add (Z.mul a d) (Z.neg (Z.mul b0 (Z.mul ((q + 2 : Nat) : Int) c1))))))) := by
        lib_ring
      exact h1.trans (by rw [hdet]; lib_ring)
  rw [sum_ext_mem K _ _ (rng (q + 2)) pt]
  exact onehot_rng K B' (q + 2) hB'

/-- Each b' has exactly one partner b. -/
theorem count_b' (hdet : Z.add (Z.mul a d) (Z.neg (Z.mul b0 (Z.mul ((q + 2 : Nat) : Int) c1))) = Z.one) (b' : Nat) :
    sum K (fun b => indK K (rU q a b0 d b b')) (rng (q + 2)) = K.one := by
  obtain ⟨k, B, hB, hk⟩ := LibHeckeRep.red_b (Z.mul a (Z.add (Z.mul a (b' : Int)) (Z.neg b0))) (q + 2) (hp0 q)
  have pt : ∀ b, b ∈ rng (q + 2) → indK K (rU q a b0 d b b') = indK K (decide (b = B)) := fun b hb => by
    have hb'' := LibBinom.mem_rng hb
    cases hr : rU q a b0 d b b' with
    | true =>
      obtain ⟨s, hs⟩ := LibIntDvdB.idvB_sound _ _ hr
      have e : b = B := LibGamma0Coset.diff_zero (q + 2) b B hb'' hB
        ⟨Z.add (Z.add (Z.mul a s) (Z.neg (Z.mul (Z.mul b0 c1) (b : Int)))) (Z.neg k), by
          rw [← hk]
          have h1 : Z.add (b : Int) (Z.neg (Z.add (Z.mul a (Z.add (Z.mul a (b' : Int)) (Z.neg b0))) (Z.mul k ((q + 2 : Nat) : Int))))
              = Z.add (Z.add (Z.mul a (Z.add (Z.add b0 (Z.mul (b : Int) d)) (Z.neg (Z.mul a (b' : Int)))))
                  (Z.mul ((q + 2 : Nat) : Int) (Z.add (Z.neg (Z.mul (Z.mul b0 c1) (b : Int))) (Z.neg k))))
                (Z.mul (b : Int) (Z.add Z.one (Z.neg (Z.add (Z.mul a d) (Z.neg (Z.mul b0 (Z.mul ((q + 2 : Nat) : Int) c1))))))) := by lib_ring
          exact h1.trans (by rw [hs, hdet]; lib_ring)⟩
      rw [e, decide_eq_true rfl]
    | false =>
      rw [decide_eq_false (fun e => ?_)]
      subst e
      refine absurd ?_ (LibIntDvdB.idvB_false (q + 2) (hp0 q) _ hr)
      refine ⟨Z.add (Z.neg (Z.mul (Z.add b0 (Z.neg (Z.mul a (b' : Int)))) (Z.mul b0 c1))) (Z.mul d k), ?_⟩
      rw [← hk]
      have h1 : Z.add (Z.add b0 (Z.mul (Z.add (Z.mul a (Z.add (Z.mul a (b' : Int)) (Z.neg b0))) (Z.mul k ((q + 2 : Nat) : Int))) d))
            (Z.neg (Z.mul a (b' : Int)))
          = Z.add (Z.mul ((q + 2 : Nat) : Int) (Z.add (Z.neg (Z.mul (Z.add b0 (Z.neg (Z.mul a (b' : Int)))) (Z.mul b0 c1))) (Z.mul d k)))
            (Z.mul (Z.add b0 (Z.neg (Z.mul a (b' : Int))))
              (Z.add Z.one (Z.neg (Z.add (Z.mul a d) (Z.neg (Z.mul b0 (Z.mul ((q + 2 : Nat) : Int) c1))))))) := by
        lib_ring
      exact h1.trans (by rw [hdet]; lib_ring)
  rw [sum_ext_mem K _ _ (rng (q + 2)) pt]
  exact onehot_rng K B (q + 2) hB
end

section
variable {V : Type} (K : CRing V)

def Up (q : Nat) (f : V × V → V) (ω : V × V) : V := sum (toSemi K) (fun b => f (actC K (U 1 b (q + 2)) ω)) (rng (q + 2))

/-- **U_p preserves Gamma_0(N)-invariance when p | N.** -/
theorem up_G0 (Nl q : Nat) (hpN : (q + 2) ∣ Nl) (f : V × V → V)
    (hf : ∀ γ, G0 Z (Nl : Int) γ → ∀ ω, f (actC K γ ω) = f ω)
    (γ : M2 Int) (hγ : G0 Z (Nl : Int) γ) (ω : V × V) : Up K q f (actC K γ ω) = Up K q f ω := by
  obtain ⟨a, b0, c, d⟩ := γ
  obtain ⟨m, hm⟩ := hpN
  obtain ⟨k, hk⟩ := hγ.2
  have hc : c = Z.mul ((q + 2 : Nat) : Int) (Z.mul (m : Int) k) := by
    rw [show c = Z.mul (Nl : Int) k from hk, hm, Int.natCast_mul]; show Z.mul (Z.mul _ _) k = _; lib_ring
  have hdet : Z.add (Z.mul a d) (Z.neg (Z.mul b0 (Z.mul ((q + 2 : Nat) : Int) (Z.mul (m : Int) k)))) = Z.one := by rw [← hc]; exact hγ.1
  unfold Up
  rw [sum_ext (toSemi K) _ (fun b => f (actC K (mmul Z (U 1 b (q + 2)) ⟨a, b0, c, d⟩) ω)) (fun b => by rw [actC_mul])]
  refine rel_sum (toSemi K) (rU q a b0 d) (rng (q + 2)) (rng (q + 2)) _ _
    (fun b _ => count_b q a b0 (Z.mul (m : Int) k) d (toSemi K) hdet b)
    (fun b' _ => count_b' q a b0 (Z.mul (m : Int) k) d (toSemi K) hdet b') (fun b b' hr => ?_)
  obtain ⟨s, hs⟩ := LibIntDvdB.idvB_sound _ _ hr
  have ht : Z.add (Z.add b0 (Z.mul (b : Int) d)) (Z.neg (Z.mul (Z.add a (Z.mul (b : Int) c)) (b' : Int)))
      = Z.mul ((q + 2 : Nat) : Int) (Z.add s (Z.neg (Z.mul (Z.mul (b : Int) (Z.mul (m : Int) k)) (b' : Int)))) := by
    calc _ = Z.add (Z.add (Z.add b0 (Z.mul (b : Int) d)) (Z.neg (Z.mul a (b' : Int))))
          (Z.neg (Z.mul (Z.mul (b : Int) c) (b' : Int))) := by lib_ring
      _ = _ := by rw [show Z.add (Z.add b0 (Z.mul (b : Int) d)) (Z.neg (Z.mul a (b' : Int))) = Z.mul ((q + 2 : Nat) : Int) s from hs, hc]; lib_ring
  rw [up_move q a b0 c d _ b b' ht, actC_mul, hf _ (g0_move Nl q a b0 c d _ b b' hγ ht)]
end

end LibTlatUp

#print axioms LibTlatUp.up_move
#print axioms LibTlatUp.det_move
#print axioms LibTlatUp.g0_move
#print axioms LibTlatUp.hp0
#print axioms LibTlatUp.count_b
#print axioms LibTlatUp.count_b'
#print axioms LibTlatUp.up_G0
