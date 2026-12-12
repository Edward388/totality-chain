/-
  lib/TlatUp2.lean — T46 shared library: iterating U_p and its invariances. For n ≥ 1 put
    (U_n f)(ω) = Σ_{b<n} f(U_(1,b,n) ω),   so that U_p of lib/TlatUp is U_(p).
    u_mul         U_(1,b',n) U_(1,b,m) = U_(1, b + m b', m n)
    uq_uq         U_m (U_n f) = U_(m n) f        (flattened index b + m b')
    up_pow        the k-th iterate of U_p is U_(p^k)
    uq_Tinv       f(T^t ω) = f(ω) for all t ⇒ (U_n f)(T^t ω) = (U_n f)(ω)
    uq_scl, uq_homog    U_n commutes with scaling the basis; homogeneity is preserved
    up_pow_G0     p | N, f Gamma_0(N)-invariant ⇒ U_(p^k) f Gamma_0(N)-invariant
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatUp
import lib.TlatHomog

namespace LibTlatUp2
open DetChain LibRing LibHamSplit LibSL2Elem LibSL2Z LibSum LibSemi LibLegSum LibRelSum LibHeckeSum LibHeckeLattice
  LibGamma0 LibHeckeAct LibTlatUp LibHeckePPs

theorem u_mul (m n b b' : Nat) : mmul Z (U 1 b' n) (U 1 b m) = U 1 (b + m * b') (m * n) := by
  apply m2_ext
  · show Z.add (Z.mul Z.one Z.one) (Z.mul (b' : Int) Z.zero) = Z.one; lib_ring
  · show Z.add (Z.mul Z.one (b : Int)) (Z.mul (b' : Int) (m : Int)) = ((b + m * b' : Nat) : Int)
    rw [Int.natCast_add, Int.natCast_mul]; show _ = Z.add (b : Int) (Z.mul (m : Int) (b' : Int)); lib_ring
  · show Z.add (Z.mul Z.zero Z.one) (Z.mul (n : Int) Z.zero) = Z.zero; lib_ring
  · show Z.add (Z.mul Z.zero (b : Int)) (Z.mul (n : Int) (m : Int)) = ((m * n : Nat) : Int)
    rw [Int.natCast_mul]; show _ = Z.mul (m : Int) (n : Int); lib_ring

section
variable {V : Type} (K : CRing V)

theorem flat (m : Nat) (g : Nat → V) : ∀ n, sum (toSemi K) g (rng (m * n))
    = sum (toSemi K) (fun i => sum (toSemi K) (fun j => g (m * i + j)) (rng m)) (rng n)
  | 0 => rfl
  | n + 1 => by
    show sum (toSemi K) g (rng (m * n + m)) = _
    rw [sum_rng_add, sum_rng_succ, flat m g n]

/-- The operator U_n (U_p of lib/TlatUp is U_(q+2)). -/
def Uq (n : Nat) (f : V × V → V) (ω : V × V) : V := sum (toSemi K) (fun b => f (actC K (U 1 b n) ω)) (rng n)

theorem up_eq (q : Nat) (f : V × V → V) (ω : V × V) : Up K q f ω = Uq K (q + 2) f ω := rfl

theorem uq_ext (n : Nat) (f g : V × V → V) (h : ∀ ω, f ω = g ω) (ω : V × V) : Uq K n f ω = Uq K n g ω :=
  sum_ext (toSemi K) _ _ (fun _ => h _) _

/-- **U_m U_n = U_(mn).** -/
theorem uq_uq (m n : Nat) (f : V × V → V) (ω : V × V) : Uq K m (Uq K n f) ω = Uq K (m * n) f ω := by
  unfold Uq
  rw [sum_ext (toSemi K) _ (fun b => sum (toSemi K) (fun b' => f (actC K (U 1 (b + m * b') (m * n)) ω)) (rng n))
    (fun _ => sum_ext (toSemi K) _ _ (fun b' => by rw [← actC_mul, u_mul]) _),
    sum_swap, flat K m _ n]
  exact sum_ext (toSemi K) _ _ (fun i => sum_ext (toSemi K) _ _ (fun j => by rw [Nat.add_comm]) _) _

theorem uq_one (f : V × V → V) (ω : V × V) : Uq K 1 f ω = f ω := by
  show K.add (f (actC K (id2 Z) ω)) K.zero = f ω
  rw [actC_id]; lib_ring

/-- Iterates of U_n. -/
def iterU (n : Nat) : Nat → (V × V → V) → V × V → V
  | 0, f => f
  | k + 1, f => iterU n k (Uq K n f)

/-- **The k-th iterate of U_n is U_(n^k).** -/
theorem up_pow (n : Nat) : ∀ k (f : V × V → V) (ω : V × V), iterU K n k f ω = Uq K (n ^ k) f ω
  | 0, f, ω => (uq_one K f ω).symm
  | k + 1, f, ω => by
    show iterU K n k (Uq K n f) ω = Uq K (n ^ k * n) f ω
    rw [up_pow n k, uq_uq]

theorem iterU_ext (n : Nat) : ∀ k (f g : V × V → V), (∀ ω, f ω = g ω) → ∀ ω, iterU K n k f ω = iterU K n k g ω
  | 0, _, _, h, ω => h ω
  | k + 1, f, g, h, ω => iterU_ext n k _ _ (uq_ext K n f g h) ω

/-- The relation j ~ j': n | t + j − j'. -/
def rT (n : Nat) (t : Int) (j j' : Nat) : Bool := LibIntDvdB.idvB n (Z.add (Z.add t (j : Int)) (Z.neg (j' : Int)))

theorem countT (n : Nat) (hn : 0 < n) (t : Int) (j : Nat) :
    sum (toSemi K) (fun j' => indK (toSemi K) (rT n t j j')) (rng n) = K.one := by
  obtain ⟨k, J, hJ, hk⟩ := LibHeckeRep.red_b (Z.add t (j : Int)) n hn
  have pt : ∀ j', j' ∈ rng n → indK (toSemi K) (rT n t j j') = indK (toSemi K) (decide (j' = J)) := fun j' hj' => by
    have hj'' := LibBinom.mem_rng hj'
    cases hr : rT n t j j' with
    | true =>
      obtain ⟨s, hs⟩ := LibIntDvdB.idvB_sound _ _ hr
      have e : j' = J := LibGamma0Coset.diff_zero n j' J hj'' hJ ⟨Z.add (Z.neg s) (Z.neg k), by
        rw [← hk]
        calc _ = Z.add (Z.neg (Z.add (Z.add t (j : Int)) (Z.neg (j' : Int)))) (Z.neg (Z.mul k (n : Int))) := by lib_ring
          _ = _ := by rw [hs]; lib_ring⟩
      rw [e, decide_eq_true rfl]
    | false =>
      rw [decide_eq_false (fun e => ?_)]
      subst e
      refine absurd ?_ (LibIntDvdB.idvB_false n hn _ hr)
      exact ⟨Z.neg k, by rw [← hk]; lib_ring⟩
  rw [sum_ext_mem (toSemi K) _ _ (rng n) pt]
  exact onehot_rng (toSemi K) J n hJ

theorem countT' (n : Nat) (hn : 0 < n) (t : Int) (j' : Nat) :
    sum (toSemi K) (fun j => indK (toSemi K) (rT n t j j')) (rng n) = K.one := by
  obtain ⟨k, J, hJ, hk⟩ := LibHeckeRep.red_b (Z.add (j' : Int) (Z.neg t)) n hn
  have pt : ∀ j, j ∈ rng n → indK (toSemi K) (rT n t j j') = indK (toSemi K) (decide (j = J)) := fun j hj => by
    have hj'' := LibBinom.mem_rng hj
    cases hr : rT n t j j' with
    | true =>
      obtain ⟨s, hs⟩ := LibIntDvdB.idvB_sound _ _ hr
      have e : j = J := LibGamma0Coset.diff_zero n j J hj'' hJ ⟨Z.add s (Z.neg k), by
        rw [← hk]
        calc _ = Z.add (Z.add (Z.add t (j : Int)) (Z.neg (j' : Int))) (Z.neg (Z.mul k (n : Int))) := by lib_ring
          _ = _ := by rw [hs]; lib_ring⟩
      rw [e, decide_eq_true rfl]
    | false =>
      rw [decide_eq_false (fun e => ?_)]
      subst e
      refine absurd ?_ (LibIntDvdB.idvB_false n hn _ hr)
      exact ⟨k, by rw [← hk]; lib_ring⟩
  rw [sum_ext_mem (toSemi K) _ _ (rng n) pt]
  exact onehot_rng (toSemi K) J n hJ

theorem t_move (n j j' : Nat) (t s : Int) (hs : Z.add (Z.add t (j : Int)) (Z.neg (j' : Int)) = Z.mul (n : Int) s) :
    mmul Z (U 1 j n) (e12 Z t) = mmul Z (e12 Z s) (U 1 j' n) := by
  apply m2_ext
  · show Z.add (Z.mul Z.one Z.one) (Z.mul (j : Int) Z.zero) = Z.add (Z.mul Z.one Z.one) (Z.mul s Z.zero); lib_ring
  · show Z.add (Z.mul Z.one t) (Z.mul (j : Int) Z.one) = Z.add (Z.mul Z.one (j' : Int)) (Z.mul s (n : Int))
    calc _ = Z.add (j' : Int) (Z.add (Z.add t (j : Int)) (Z.neg (j' : Int))) := by lib_ring
      _ = _ := by rw [hs]; lib_ring
  · show Z.add (Z.mul Z.zero Z.one) (Z.mul (n : Int) Z.zero) = Z.add (Z.mul Z.zero Z.one) (Z.mul Z.one Z.zero); lib_ring
  · show Z.add (Z.mul Z.zero t) (Z.mul (n : Int) Z.one) = Z.add (Z.mul Z.zero (j' : Int)) (Z.mul Z.one (n : Int)); lib_ring

/-- **U_n preserves invariance under all translations T^t.** -/
theorem uq_Tinv (n : Nat) (hn : 0 < n) (f : V × V → V) (hfT : ∀ b ω, f (actC K (e12 Z b) ω) = f ω) (t : Int)
    (ω : V × V) : Uq K n f (actC K (e12 Z t) ω) = Uq K n f ω := by
  unfold Uq
  rw [sum_ext (toSemi K) _ (fun j => f (actC K (mmul Z (U 1 j n) (e12 Z t)) ω)) (fun j => by rw [actC_mul])]
  refine rel_sum (toSemi K) (rT n t) (rng n) (rng n) _ _ (fun j _ => countT K n hn t j) (fun j' _ => countT' K n hn t j')
    (fun j j' hr => ?_)
  obtain ⟨s, hs⟩ := LibIntDvdB.idvB_sound _ _ hr
  rw [t_move n j j' t s hs, actC_mul, hfT]

theorem uq_scl (n : Nat) (f : V × V → V) (s : V) (ω : V × V) :
    Uq K n f (scl K s ω) = Uq K n (fun w => f (scl K s w)) ω := by
  unfold Uq
  exact sum_ext (toSemi K) _ _ (fun x => by rw [LibTlatHomog.actC_scl]) _

/-- **Homogeneity is preserved by U_n.** -/
theorem uq_homog (n : Nat) (f : V × V → V) (s c : V) (hc : ∀ ω, f (scl K s ω) = K.mul c (f ω)) (ω : V × V) :
    Uq K n f (scl K s ω) = K.mul c (Uq K n f ω) := by
  rw [uq_scl, uq_ext K n _ _ hc]
  unfold Uq
  exact (mul_sum (toSemi K) c _ (rng n)).symm

/-- **U_(p^k) preserves Gamma_0(N)-invariance when p | N.** -/
theorem up_pow_G0 (Nl q : Nat) (hpN : (q + 2) ∣ Nl) : ∀ (k : Nat) (f : V × V → V),
    (∀ γ, G0 Z (Nl : Int) γ → ∀ ω, f (actC K γ ω) = f ω) →
    ∀ γ, G0 Z (Nl : Int) γ → ∀ ω, Uq K ((q + 2) ^ k) f (actC K γ ω) = Uq K ((q + 2) ^ k) f ω
  | 0, f, hf, γ, hγ, ω => by
    show Uq K 1 f (actC K γ ω) = Uq K 1 f ω
    rw [uq_one, uq_one]; exact hf γ hγ ω
  | k + 1, f, hf, γ, hγ, ω => by
    show Uq K ((q + 2) ^ k * (q + 2)) f (actC K γ ω) = Uq K ((q + 2) ^ k * (q + 2)) f ω
    rw [← uq_uq, ← uq_uq]
    exact up_pow_G0 Nl q hpN k (Up K q f) (fun γ hγ ω => up_G0 K Nl q hpN f hf γ hγ ω) γ hγ ω
end

end LibTlatUp2

#print axioms LibTlatUp2.u_mul
#print axioms LibTlatUp2.flat
#print axioms LibTlatUp2.up_eq
#print axioms LibTlatUp2.uq_ext
#print axioms LibTlatUp2.uq_uq
#print axioms LibTlatUp2.uq_one
#print axioms LibTlatUp2.up_pow
#print axioms LibTlatUp2.iterU_ext
#print axioms LibTlatUp2.countT
#print axioms LibTlatUp2.countT'
#print axioms LibTlatUp2.t_move
#print axioms LibTlatUp2.uq_Tinv
#print axioms LibTlatUp2.uq_scl
#print axioms LibTlatUp2.uq_homog
#print axioms LibTlatUp2.up_pow_G0
