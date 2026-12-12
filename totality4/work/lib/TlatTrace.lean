/-
  lib/TlatTrace.lean — T46 shared library: the trace from Gamma_0(p) to SL_2(ℤ) on lattice functions, p prime.
  With the p + 1 coset representatives I and R_j = S T^j = [[0, −1], [1, j]] (j < p),
    (Tr f)(ω) = f(ω) + Σ_{j<p} f(R_j ω)
  is SL_2(ℤ)-invariant when f is Gamma_0(p)-invariant. Right multiplication permutes the cosets:
  R_j T = R_(j+1), R_p = [[1, 0], [−p, 1]] R_0; R_0 S = −I; R_a S = γ R_b with γ ∈ Gamma_0(p) when p | a b + 1.
    sum_first, sum_shift      Σ_{j<n+1} g j = g 0 + Σ_{j<n} g(j+1); g n = g 0 ⇒ Σ_{j<n} g(j+1) = Σ_{j<n} g j
    rT_succ, rP, r0_S, rS     the matrix identities
    countS, countS'           each a ∈ {1, …, p−1} has exactly one b with p | a b + 1 (p prime: inverse mod p)
    tr_T, tr_S                Tr f is invariant under T and S
    tr_inv                    Tr f is SL_2(ℤ)-invariant
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatNeben
import lib.Gamma0Cover

namespace LibTlatTrace
open DetChain LibRing LibHamSplit LibSL2Elem LibSL2Z LibSum LibSemi LibLegSum LibRelSum LibHeckeLattice LibGamma0

/-- The coset representative S T^j. -/
def R (j : Int) : M2 Int := ⟨Z.zero, Z.neg Z.one, Z.one, j⟩

theorem rT_succ (t : Int) : mmul Z (R t) (e12 Z Z.one) = R (Z.add t Z.one) := by
  apply m2_ext
  · show Z.add (Z.mul Z.zero Z.one) (Z.mul (Z.neg Z.one) Z.zero) = Z.zero; lib_ring
  · show Z.add (Z.mul Z.zero Z.one) (Z.mul (Z.neg Z.one) Z.one) = Z.neg Z.one; lib_ring
  · show Z.add (Z.mul Z.one Z.one) (Z.mul t Z.zero) = Z.one; lib_ring
  · show Z.add (Z.mul Z.one Z.one) (Z.mul t Z.one) = Z.add t Z.one; lib_ring

theorem rP (p : Int) : R p = mmul Z ⟨Z.one, Z.zero, Z.neg p, Z.one⟩ (R Z.zero) := by
  apply m2_ext
  · show Z.zero = Z.add (Z.mul Z.one Z.zero) (Z.mul Z.zero Z.one); lib_ring
  · show Z.neg Z.one = Z.add (Z.mul Z.one (Z.neg Z.one)) (Z.mul Z.zero Z.zero); lib_ring
  · show Z.one = Z.add (Z.mul (Z.neg p) Z.zero) (Z.mul Z.one Z.one); lib_ring
  · show p = Z.add (Z.mul (Z.neg p) (Z.neg Z.one)) (Z.mul Z.one Z.zero); lib_ring

theorem r0_S : mmul Z (R Z.zero) sS = negI Z := by
  apply m2_ext
  · show Z.add (Z.mul Z.zero Z.zero) (Z.mul (Z.neg Z.one) Z.one) = Z.neg Z.one; lib_ring
  · show Z.add (Z.mul Z.zero (Z.neg Z.one)) (Z.mul (Z.neg Z.one) Z.zero) = Z.zero; lib_ring
  · show Z.add (Z.mul Z.one Z.zero) (Z.mul Z.zero Z.one) = Z.zero; lib_ring
  · show Z.add (Z.mul Z.one (Z.neg Z.one)) (Z.mul Z.zero Z.zero) = Z.neg Z.one; lib_ring

theorem rS (a b : Int) :
    mmul Z (R a) sS = mmul Z ⟨Z.neg b, Z.neg Z.one, Z.add (Z.mul a b) Z.one, a⟩ (R b) := by
  apply m2_ext
  · show Z.add (Z.mul Z.zero Z.zero) (Z.mul (Z.neg Z.one) Z.one) = Z.add (Z.mul (Z.neg b) Z.zero) (Z.mul (Z.neg Z.one) Z.one)
    lib_ring
  · show Z.add (Z.mul Z.zero (Z.neg Z.one)) (Z.mul (Z.neg Z.one) Z.zero)
      = Z.add (Z.mul (Z.neg b) (Z.neg Z.one)) (Z.mul (Z.neg Z.one) b); lib_ring
  · show Z.add (Z.mul Z.one Z.zero) (Z.mul a Z.one) = Z.add (Z.mul (Z.add (Z.mul a b) Z.one) Z.zero) (Z.mul a Z.one); lib_ring
  · show Z.add (Z.mul Z.one (Z.neg Z.one)) (Z.mul a Z.zero)
      = Z.add (Z.mul (Z.add (Z.mul a b) Z.one) (Z.neg Z.one)) (Z.mul a b); lib_ring

theorem rS_G0 (N a b : Int) (h : dv Z N (Z.add (Z.mul a b) Z.one)) :
    G0 Z N (⟨Z.neg b, Z.neg Z.one, Z.add (Z.mul a b) Z.one, a⟩ : M2 Int) := by
  refine ⟨?_, h⟩
  show Z.add (Z.mul (Z.neg b) a) (Z.neg (Z.mul (Z.neg Z.one) (Z.add (Z.mul a b) Z.one))) = Z.one; lib_ring

theorem rP_G0 (p : Int) : G0 Z p (⟨Z.one, Z.zero, Z.neg p, Z.one⟩ : M2 Int) := by
  refine ⟨?_, ⟨Z.neg Z.one, by show Z.neg p = Z.mul p (Z.neg Z.one); lib_ring⟩⟩
  show Z.add (Z.mul Z.one Z.one) (Z.neg (Z.mul Z.zero (Z.neg p))) = Z.one; lib_ring

/-- The relation on {1, …, p − 1} (index j ↦ j + 1): p | (j+1)(j'+1) + 1. -/
def rel (q j j' : Nat) : Bool :=
  LibIntDvdB.idvB (q + 2) (Z.add (Z.mul ((j + 1 : Nat) : Int) ((j' + 1 : Nat) : Int)) Z.one)

theorem rel_symm (q j j' : Nat) : rel q j j' = rel q j' j := by
  unfold rel
  rw [show Z.add (Z.mul ((j + 1 : Nat) : Int) ((j' + 1 : Nat) : Int)) Z.one
      = Z.add (Z.mul ((j' + 1 : Nat) : Int) ((j + 1 : Nat) : Int)) Z.one by lib_ring]

section
variable {V : Type} (K : CRing V)

theorem sum_first (g : Nat → V) : ∀ n, sum (toSemi K) g (rng (n + 1))
    = K.add (g 0) (sum (toSemi K) (fun j => g (j + 1)) (rng n))
  | 0 => by
    rw [sum_rng_succ]
    show K.add K.zero (g 0) = K.add (g 0) K.zero; lib_ring
  | n + 1 => by
    rw [sum_rng_succ, sum_first g n, sum_rng_succ]
    exact K.add_assoc _ _ _

theorem sum_shift (g : Nat → V) (n : Nat) (hg : g n = g 0) :
    sum (toSemi K) (fun j => g (j + 1)) (rng n) = sum (toSemi K) g (rng n) := by
  have h := sum_first K g n
  rw [sum_rng_succ, hg] at h
  have h' : K.add (sum (toSemi K) g (rng n)) (g 0) = K.add (g 0) (sum (toSemi K) (fun j => g (j + 1)) (rng n)) := h
  generalize sum (toSemi K) g (rng n) = A at h'
  generalize sum (toSemi K) (fun j => g (j + 1)) (rng n) = B at h'
  calc B = K.add (K.add (g 0) B) (K.neg (g 0)) := by lib_ring
    _ = K.add (K.add A (g 0)) (K.neg (g 0)) := by rw [h']
    _ = A := by lib_ring

theorem not_dvd_small (q a : Nat) (h0 : 0 < a) (ha : a < q + 2) : ¬ LibGcd.IDv ((q + 2 : Nat) : Int) (a : Int) :=
  fun ⟨c, hc⟩ => by
    have e : a = 0 := LibGamma0Coset.diff_zero (q + 2) a 0 ha (Nat.zero_lt_succ _)
      ⟨c, by show Z.add (a : Int) (Z.neg Z.zero) = _; rw [show Z.add (a : Int) (Z.neg Z.zero) = (a : Int) by lib_ring]; exact hc⟩
    subst e; exact Nat.lt_irrefl 0 h0

theorem countS (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (j : Nat) (hj : j < q + 1) :
    sum (toSemi K) (fun j' => indK (toSemi K) (rel q j j')) (rng (q + 1)) = K.one := by
  have hp : 0 < q + 2 := Nat.zero_lt_succ _
  obtain ⟨w, c, hc⟩ := LibChi11.inv_mod (p := q + 2) hP
    (not_dvd_small q (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj))
  have hc' : Z.add (Z.mul w ((j + 1 : Nat) : Int)) (Z.neg Z.one) = Z.mul ((q + 2 : Nat) : Int) c := hc
  obtain ⟨k, B, hB, hk⟩ := LibHeckeRep.red_b (Z.neg w) (q + 2) hp
  cases B with
  | zero =>
    exfalso
    have e : (1 : Nat) = 0 := LibGamma0Coset.diff_zero (q + 2) 1 0 (Nat.succ_lt_succ (Nat.zero_lt_succ _)) hp
      ⟨Z.add (Z.mul ((j + 1 : Nat) : Int) k) (Z.neg c), by
        have hw : w = Z.mul k ((q + 2 : Nat) : Int) := by
          rw [show w = Z.add (Z.mul k ((q + 2 : Nat) : Int)) (Z.neg (Z.add (Z.neg w) (Z.mul k ((q + 2 : Nat) : Int)))) by lib_ring, hk]
          show _ = Z.mul k ((q + 2 : Nat) : Int)
          rw [show ((0 : Nat) : Int) = Z.zero from rfl]; lib_ring
        show Z.add Z.one (Z.neg Z.zero) = _
        calc Z.add Z.one (Z.neg Z.zero) = Z.add (Z.mul w ((j + 1 : Nat) : Int)) (Z.neg (Z.add (Z.mul w ((j + 1 : Nat) : Int)) (Z.neg Z.one))) := by lib_ring
          _ = _ := by rw [hc', hw]; lib_ring⟩
    exact Nat.noConfusion e
  | succ B' =>
    have pt : ∀ j', j' ∈ rng (q + 1) → indK (toSemi K) (rel q j j') = indK (toSemi K) (decide (j' = B')) := fun j' hj' => by
      have hj'' := LibBinom.mem_rng hj'
      cases hr : rel q j j' with
      | true =>
        obtain ⟨s, hs⟩ := LibIntDvdB.idvB_sound _ _ hr
        have e : j' + 1 = B' + 1 := LibGamma0Coset.diff_zero (q + 2) (j' + 1) (B' + 1) (Nat.succ_lt_succ hj'') hB
          ⟨Z.add (Z.add (Z.neg (Z.mul ((j' + 1 : Nat) : Int) c)) (Z.mul w s)) (Z.neg k), by
            rw [← hk]
            calc _ = Z.add (Z.add (Z.neg (Z.mul ((j' + 1 : Nat) : Int) (Z.add (Z.mul w ((j + 1 : Nat) : Int)) (Z.neg Z.one))))
                  (Z.mul w (Z.add (Z.mul ((j + 1 : Nat) : Int) ((j' + 1 : Nat) : Int)) Z.one)))
                  (Z.neg (Z.mul k ((q + 2 : Nat) : Int))) := by lib_ring
              _ = _ := by rw [hc', hs]; lib_ring⟩
        rw [Nat.succ.inj e, decide_eq_true rfl]
      | false =>
        rw [decide_eq_false (fun e => ?_)]
        subst e
        refine absurd ?_ (LibIntDvdB.idvB_false (q + 2) hp _ hr)
        refine ⟨Z.add (Z.neg c) (Z.mul ((j + 1 : Nat) : Int) k), ?_⟩
        rw [← hk]
        calc _ = Z.add (Z.neg (Z.add (Z.mul w ((j + 1 : Nat) : Int)) (Z.neg Z.one)))
              (Z.mul ((j + 1 : Nat) : Int) (Z.mul k ((q + 2 : Nat) : Int))) := by lib_ring
          _ = _ := by rw [hc']; lib_ring
    rw [sum_ext_mem (toSemi K) _ _ (rng (q + 1)) pt]
    exact onehot_rng (toSemi K) B' (q + 1) (Nat.lt_of_succ_lt_succ hB)

theorem countS' (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (j' : Nat) (hj : j' < q + 1) :
    sum (toSemi K) (fun j => indK (toSemi K) (rel q j j')) (rng (q + 1)) = K.one := by
  rw [sum_ext (toSemi K) _ _ (fun j => by rw [rel_symm]) _]
  exact countS K q hP j' hj

/-- The trace from Gamma_0(p) to SL_2(ℤ), p = q + 2. -/
def Tr (q : Nat) (f : V × V → V) (ω : V × V) : V :=
  K.add (f ω) (sum (toSemi K) (fun (j : Nat) => f (actC K (R (j : Int)) ω)) (rng (q + 2)))

section
variable (q : Nat) (f : V × V → V) (hf : ∀ γ, G0 Z ((q + 2 : Nat) : Int) γ → ∀ ω, f (actC K γ ω) = f ω)
include hf

theorem tr_T (ω : V × V) : Tr K q f (actC K (e12 Z Z.one) ω) = Tr K q f ω := by
  unfold Tr
  rw [hf _ (g0_e12 Z _ Z.one)]
  refine congrArg (K.add (f ω)) ?_
  rw [sum_ext (toSemi K) _ (fun j => f (actC K (R ((j + 1 : Nat) : Int)) ω)) (fun j => by
    rw [← actC_mul, rT_succ]; rfl)]
  refine sum_shift K (fun (j : Nat) => f (actC K (R (j : Int)) ω)) (q + 2) ?_
  show f (actC K (R ((q + 2 : Nat) : Int)) ω) = f (actC K (R Z.zero) ω)
  rw [rP, actC_mul, hf _ (rP_G0 _)]

theorem tr_S (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (ω : V × V) : Tr K q f (actC K sS ω) = Tr K q f ω := by
  unfold Tr
  rw [sum_first K (fun (j : Nat) => f (actC K (R (j : Int)) (actC K sS ω))) (q + 1),
    sum_first K (fun (j : Nat) => f (actC K (R (j : Int)) ω)) (q + 1)]
  have h0 : f (actC K (R ((0 : Nat) : Int)) (actC K sS ω)) = f ω := by
    show f (actC K (R Z.zero) (actC K sS ω)) = f ω
    rw [← actC_mul, r0_S, hf _ (g0_negI Z _)]
  have hS : f (actC K sS ω) = f (actC K (R ((0 : Nat) : Int)) ω) := rfl
  have hsum : sum (toSemi K) (fun j => f (actC K (R ((j + 1 : Nat) : Int)) (actC K sS ω))) (rng (q + 1))
      = sum (toSemi K) (fun j => f (actC K (R ((j + 1 : Nat) : Int)) ω)) (rng (q + 1)) := by
    refine rel_sum (toSemi K) (rel q) (rng (q + 1)) (rng (q + 1)) _ _
      (fun j hj => countS K q hP j (LibBinom.mem_rng hj)) (fun j' hj' => countS' K q hP j' (LibBinom.mem_rng hj'))
      (fun j j' hr => ?_)
    obtain ⟨s, hs⟩ := LibIntDvdB.idvB_sound _ _ hr
    show f (actC K (R ((j + 1 : Nat) : Int)) (actC K sS ω)) = f (actC K (R ((j' + 1 : Nat) : Int)) ω)
    rw [← actC_mul, rS _ ((j' + 1 : Nat) : Int), actC_mul, hf _ (rS_G0 _ _ _ ⟨s, hs⟩)]
  show K.add (f (actC K sS ω)) (K.add (f (actC K (R ((0 : Nat) : Int)) (actC K sS ω)))
      (sum (toSemi K) (fun j => f (actC K (R ((j + 1 : Nat) : Int)) (actC K sS ω))) (rng (q + 1))))
    = K.add (f ω) (K.add (f (actC K (R ((0 : Nat) : Int)) ω))
      (sum (toSemi K) (fun j => f (actC K (R ((j + 1 : Nat) : Int)) ω)) (rng (q + 1))))
  rw [h0, hS, hsum]
  generalize f ω = x
  generalize f (actC K (R ((0 : Nat) : Int)) ω) = y
  generalize sum (toSemi K) (fun j => f (actC K (R ((j + 1 : Nat) : Int)) ω)) (rng (q + 1)) = z
  lib_ring

/-- **The trace of a Gamma_0(p)-invariant function is SL_2(ℤ)-invariant.** -/
theorem tr_inv (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (M : M2 Int) (hM : det2 Z M = Z.one) (ω : V × V) :
    Tr K q f (actC K M ω) = Tr K q f ω :=
  inv_ST K (Tr K q f) (tr_S K q f hf hP) (tr_T K q f hf) M hM ω
end
end

end LibTlatTrace

#print axioms LibTlatTrace.rT_succ
#print axioms LibTlatTrace.rP
#print axioms LibTlatTrace.r0_S
#print axioms LibTlatTrace.rS
#print axioms LibTlatTrace.rS_G0
#print axioms LibTlatTrace.rP_G0
#print axioms LibTlatTrace.rel_symm
#print axioms LibTlatTrace.sum_first
#print axioms LibTlatTrace.sum_shift
#print axioms LibTlatTrace.not_dvd_small
#print axioms LibTlatTrace.countS
#print axioms LibTlatTrace.countS'
#print axioms LibTlatTrace.tr_T
#print axioms LibTlatTrace.tr_S
#print axioms LibTlatTrace.tr_inv
