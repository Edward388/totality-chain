/-
  lib/TlatNebDec.lean — T46 shared library: splitting a Gamma_1(N)-invariant lattice function into eigenfunctions of
  one diamond operator. Let γ ∈ Gamma_0(N) with γ^m ∈ Gamma_1(N) (so ⟨d⟩^m = 1), and ρ_k, σ_k (k < m) elements with
  σ_k ρ_k = 1, ρ_k^m = 1, Σ_{k<m} ρ_k^j = 0 for 0 < j < m, and m invertible (e.g. ρ_k = η^k, η a primitive m-th root
  of unity). Then P_k f(ω) = m⁻¹ Σ_{j<m} ρ_k^j f(γ^j ω) satisfies
    P_k f(γ ω) = σ_k P_k f(ω)       (an eigenfunction of ⟨d⟩ with eigenvalue σ_k)
    Σ_{k<m} P_k f = f                (f is the sum of its components).
    ones, shift_seq, orth_seq        the sequence lemmas: Σ_{j<m} ρ^j a(j+1) = σ Σ_{j<m} ρ^j a j if a m = a 0;
                                     Σ_k Σ_{j<m} ρ_k^j a j = m · a 0 under orthogonality
    gp, gp_g0, seq_step              matrix powers γ^j, in Gamma_0(N), f(γ^j (γ ω)) = f(γ^(j+1) ω)
    dec_eigen, dec_sum               the two statements above
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatTrace2

namespace LibTlatNebDec
open DetChain LibRing LibHamSplit LibHamSL2 LibSL2Elem LibSL2Z LibSum LibSemi LibHeckeLattice LibGamma0 LibTlatTrace

section
variable {V : Type} (K : CRing V)

theorem ones : ∀ n, sum (toSemi K) (fun _ => K.one) (rng n) = castN K n
  | 0 => rfl
  | n + 1 => by
    rw [sum_rng_succ, ones n]
    show K.add (castN K n) K.one = K.add K.one (castN K n)
    exact K.add_comm _ _

/-- **Shift**: if a m = a 0, ρ^m = 1 and σ ρ = 1 then Σ_{j<m} ρ^j a(j+1) = σ Σ_{j<m} ρ^j a j. -/
theorem shift_seq (ρ σ : V) (hsr : K.mul σ ρ = K.one) (a : Nat → V) :
    ∀ n, pw K ρ (n + 1) = K.one → a (n + 1) = a 0 →
    sum (toSemi K) (fun j => K.mul (pw K ρ j) (a (j + 1))) (rng (n + 1))
      = K.mul σ (sum (toSemi K) (fun j => K.mul (pw K ρ j) (a j)) (rng (n + 1))) := fun n hm ha => by
  rw [sum_rng_succ, ha, sum_first K (fun j => K.mul (pw K ρ j) (a j)) n]
  have hm' : K.mul (pw K ρ n) ρ = K.one := hm
  have hn : pw K ρ n = σ := by
    calc pw K ρ n = K.mul (pw K ρ n) (K.mul σ ρ) := by rw [hsr]; lib_ring
      _ = K.mul σ (K.mul (pw K ρ n) ρ) := by lib_ring
      _ = σ := by rw [hm']; lib_ring
  have hs : sum (toSemi K) (fun j => K.mul (pw K ρ j) (a (j + 1))) (rng n)
      = K.mul σ (sum (toSemi K) (fun j => K.mul (pw K ρ (j + 1)) (a (j + 1))) (rng n)) := by
    refine Eq.trans (sum_ext (toSemi K) _ (fun j => K.mul σ (K.mul (pw K ρ (j + 1)) (a (j + 1)))) (fun j => ?_) _)
      (mul_sum (toSemi K) σ _ _).symm
    show K.mul (pw K ρ j) (a (j + 1)) = K.mul σ (K.mul (K.mul (pw K ρ j) ρ) (a (j + 1)))
    calc K.mul (pw K ρ j) (a (j + 1)) = K.mul (K.mul σ ρ) (K.mul (pw K ρ j) (a (j + 1))) := by rw [hsr]; lib_ring
      _ = _ := by lib_ring
  rw [hs, hn]
  show K.add (K.mul σ _) (K.mul σ (a 0)) = K.mul σ (K.add (K.mul K.one (a 0)) _)
  generalize sum (toSemi K) (fun j => K.mul (pw K ρ (j + 1)) (a (j + 1))) (rng n) = X
  lib_ring

/-- **Orthogonality**: Σ_{k<m} Σ_{j<m} ρ_k^j a j = m · a 0 when Σ_k ρ_k^j = 0 for 0 < j < m. -/
theorem orth_seq (m : Nat) (ρ : Nat → V) (horth : ∀ j, 0 < j → j < m → sum (toSemi K) (fun k => pw K (ρ k) j) (rng m) = K.zero)
    (a : Nat → V) (hm : 0 < m) :
    sum (toSemi K) (fun k => sum (toSemi K) (fun j => K.mul (pw K (ρ k) j) (a j)) (rng m)) (rng m)
      = K.mul (castN K m) (a 0) := by
  rw [sum_swap (toSemi K) (fun k j => K.mul (pw K (ρ k) j) (a j)) (rng m) (rng m)]
  have pt : ∀ j, j ∈ rng m → sum (toSemi K) (fun k => K.mul (pw K (ρ k) j) (a j)) (rng m)
      = K.mul (sum (toSemi K) (fun k => pw K (ρ k) j) (rng m)) (a j) := fun j _ => (sum_mul (toSemi K) _ _ _).symm
  rw [sum_ext_mem (toSemi K) _ _ (rng m) pt]
  cases m with
  | zero => exact absurd hm (Nat.lt_irrefl 0)
  | succ n =>
    rw [sum_first K (fun j => K.mul (sum (toSemi K) (fun k => pw K (ρ k) j) (rng (n + 1))) (a j)) n]
    have z : ∀ j, j ∈ rng n → K.mul (sum (toSemi K) (fun k => pw K (ρ k) (j + 1)) (rng (n + 1))) (a (j + 1)) = K.zero :=
      fun j hj => by
        rw [horth (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ (LibBinom.mem_rng hj))]
        show K.mul K.zero (a (j + 1)) = K.zero; lib_ring
    rw [sum_ext_mem (toSemi K) _ (fun _ => (toSemi K).zero) (rng n) z, sum_zero (toSemi K)]
    show K.add (K.mul (sum (toSemi K) (fun _ => K.one) (rng (n + 1))) (a 0)) K.zero = _
    rw [ones]; lib_ring

/-- Matrix powers γ^j (γ^(j+1) = γ^j γ). -/
def gp (G : M2 Int) : Nat → M2 Int
  | 0 => id2 Z
  | j + 1 => mmul Z (gp G j) G

theorem gp_g0 (N : Int) (G : M2 Int) (hG : G0 Z N G) : ∀ j, G0 Z N (gp G j)
  | 0 => g0_one Z N
  | j + 1 => g0_mul Z N (gp_g0 N G hG j) hG

theorem seq_step (f : V × V → V) (G : M2 Int) (ω : V × V) (j : Nat) :
    f (actC K (gp G j) (actC K G ω)) = f (actC K (gp G (j + 1)) ω) := by
  show _ = f (actC K (mmul Z (gp G j) G) ω)
  rw [actC_mul]

/-- The component P_k f = m⁻¹ Σ_{j<m} ρ^j f(γ^j ·). -/
def P (m : Nat) (minv ρ : V) (G : M2 Int) (f : V × V → V) (ω : V × V) : V :=
  K.mul minv (sum (toSemi K) (fun j => K.mul (pw K ρ j) (f (actC K (gp G j) ω))) (rng m))

/-- **Eigenfunction**: P_k f(γ ω) = σ_k P_k f(ω). -/
theorem dec_eigen (N : Int) (m : Nat) (hm : 0 < m) (minv ρ σ : V) (hsr : K.mul σ ρ = K.one) (hρ : pw K ρ m = K.one)
    (f : V × V → V) (hf : ∀ γ, G1 Z N γ → ∀ ω, f (actC K γ ω) = f ω) (G : M2 Int) (hGm : G1 Z N (gp G m))
    (ω : V × V) : P K m minv ρ G f (actC K G ω) = K.mul σ (P K m minv ρ G f ω) := by
  unfold P
  rw [sum_ext (toSemi K) _ (fun j => K.mul (pw K ρ j) (f (actC K (gp G (j + 1)) ω))) (fun j => by rw [seq_step K f G ω j])]
  cases m with
  | zero => exact absurd hm (Nat.lt_irrefl 0)
  | succ n =>
    rw [shift_seq K ρ σ hsr (fun j => f (actC K (gp G j) ω)) n hρ (by
      show f (actC K (gp G (n + 1)) ω) = f (actC K (id2 Z) ω)
      rw [hf _ hGm, actC_id])]
    generalize sum (toSemi K) (fun j => K.mul (pw K ρ j) (f (actC K (gp G j) ω))) (rng (n + 1)) = X
    lib_ring

/-- **Decomposition**: Σ_{k<m} P_k f = f. -/
theorem dec_sum (m : Nat) (hm : 0 < m) (minv : V) (hinv : K.mul minv (castN K m) = K.one) (ρ : Nat → V)
    (horth : ∀ j, 0 < j → j < m → sum (toSemi K) (fun k => pw K (ρ k) j) (rng m) = K.zero)
    (G : M2 Int) (f : V × V → V) (ω : V × V) :
    sum (toSemi K) (fun k => P K m minv (ρ k) G f ω) (rng m) = f ω := by
  unfold P
  rw [show sum (toSemi K) (fun k => K.mul minv (sum (toSemi K) (fun j => K.mul (pw K (ρ k) j) (f (actC K (gp G j) ω))) (rng m))) (rng m)
      = K.mul minv (sum (toSemi K) (fun k => sum (toSemi K) (fun j => K.mul (pw K (ρ k) j) (f (actC K (gp G j) ω))) (rng m)) (rng m))
      from (mul_sum (toSemi K) minv _ _).symm, orth_seq K m ρ horth (fun j => f (actC K (gp G j) ω)) hm]
  show K.mul minv (K.mul (castN K m) (f (actC K (id2 Z) ω))) = f ω
  rw [actC_id]
  calc K.mul minv (K.mul (castN K m) (f ω)) = K.mul (K.mul minv (castN K m)) (f ω) := by lib_ring
    _ = f ω := by rw [hinv]; lib_ring
end

end LibTlatNebDec

#print axioms LibTlatNebDec.ones
#print axioms LibTlatNebDec.shift_seq
#print axioms LibTlatNebDec.orth_seq
#print axioms LibTlatNebDec.gp_g0
#print axioms LibTlatNebDec.seq_step
#print axioms LibTlatNebDec.dec_eigen
#print axioms LibTlatNebDec.dec_sum
