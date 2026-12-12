/-
  lib/TlatCommAll.lean — T46 shared library: all Hecke operators T_m, T_n commute on lattice functions invariant
  under the translations T^b (hence on SL_2(ℤ)- and Gamma_0(N)-invariant ones), with no coprimality condition.
  Factor m = p^a M (p ∤ M, lib/PrimePow.split_q): T_m = T_(p^a) T_M (coprime, HeckeMul.hecke_mul_T), T_(p^a) commutes
  with every T_n (n = p^b N, TlatComm.comm_pp and coprime multiplicativity), and induct on m.
    ep, ep_spec        ep k + 1 = p^k (recursive, avoiding truncated subtraction)
    comm_ppow          T_(p^a) T_n = T_n T_(p^a)
    comm_all           T_m T_n = T_n T_m
    comm_all_G0        the same for Gamma_0(N)-invariant f
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatComm
import lib.PrimePow

namespace LibTlatCommAll
open DetChain LibRing LibSum LibSemi LibHeckeLattice LibTlatLin LibCRTList

def ep (q : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (q + 2) * ep q k + (q + 1)

theorem ep_spec (q : Nat) : ∀ k, ep q k + 1 = (q + 2) ^ k
  | 0 => rfl
  | k + 1 => by
    show (q + 2) * ep q k + (q + 1) + 1 = (q + 2) ^ (k + 1)
    rw [Nat.pow_succ, ← ep_spec q k]; lib_nat

theorem plus_one_of_pos {n : Nat} (h : 0 < n) : ∃ n', n = n' + 1 := by
  cases n with
  | zero => exact absurd h (Nat.lt_irrefl 0)
  | succ n' => exact ⟨n', rfl⟩

variable {V : Type} (K : CRing V)

/-- **T_(p^a) commutes with every T_n.** -/
theorem comm_ppow (q : Nat) (hp : LibPrimePow.Prime (q + 2)) (a n' : Nat)
    (f : V × V → V) (hfT : ∀ b ω, f (actC K (LibSL2Elem.e12 LibSL2Z.Z b) ω) = f ω) (ω : V × V) :
    Tlat K (ep q a) (fun w => Tlat K n' f w) ω = Tlat K n' (fun w => Tlat K (ep q a) f w) ω := by
  obtain ⟨b, N0, hn, hN0⟩ := LibPrimePow.split_q hp (n' + 1) (n' + 1) (Nat.le_refl _) (Nat.succ_le_succ (Nat.zero_le n'))
  obtain ⟨N0', eN0⟩ := plus_one_of_pos (show 0 < N0 by
    cases N0 with
    | zero => exact Nat.noConfusion (hn.trans (Nat.mul_zero _))
    | succ k => exact Nat.succ_le_succ (Nat.zero_le k))
  subst eN0
  have hT : ∀ g : V × V → V, (∀ b ω, g (actC K (LibSL2Elem.e12 LibSL2Z.Z b) ω) = g ω) → ∀ k b ω,
      Tlat K k g (actC K (LibSL2Elem.e12 LibSL2Z.Z b) ω) = Tlat K k g ω :=
    fun g hg k b ω => LibTlatTinv.tlat_Tinv K k g hg b ω
  have hNb : (ep q b + 1) * (N0' + 1) = n' + 1 := by rw [ep_spec, hn]
  have hcb : cop (ep q b + 1) (N0' + 1) := by rw [ep_spec]; exact LibPrimePow.cop_pow hp hN0 b
  have hca : cop (ep q a + 1) (N0' + 1) := by rw [ep_spec]; exact LibPrimePow.cop_pow hp hN0 a
  obtain ⟨K', hK'⟩ : ∃ K', (ep q a + 1) * (N0' + 1) = K' + 1 := ⟨(ep q a + 1) * (N0' + 1) - 1, by
    show _ = Nat.pred ((ep q a + 1) * (N0' + 1)) + 1
    rw [show (ep q a + 1) * (N0' + 1) = Nat.succ ((ep q a + 1) * N0' + ep q a) by lib_nat]; rfl⟩
  have he : ∀ k, ep q k + 1 = (q + 2) ^ k := ep_spec q
  calc Tlat K (ep q a) (fun w => Tlat K n' f w) ω
      = Tlat K (ep q a) (fun w => Tlat K (ep q b) (fun v => Tlat K N0' f v) w) ω :=
        tlat_ext K _ _ _ (fun w => (LibHeckeMul.hecke_mul_T K (ep q b) N0' n' hNb hcb f hfT w).symm) ω
    _ = Tlat K (ep q b) (fun w => Tlat K (ep q a) (fun v => Tlat K N0' f v) w) ω :=
        LibTlatComm.comm_pp K q hp (ep q) he (fun v => Tlat K N0' f v) (hT f hfT N0') a b ω
    _ = Tlat K (ep q b) (fun w => Tlat K N0' (fun v => Tlat K (ep q a) f v) w) ω :=
        tlat_ext K _ _ _ (fun w => (LibHeckeMul.hecke_mul_T K (ep q a) N0' K' hK' hca f hfT w).trans
          (LibHeckeMul.hecke_mul_T K N0' (ep q a) K' (by rw [Nat.mul_comm]; exact hK') (LibCopDiv.cop_symm hca) f hfT w).symm) ω
    _ = Tlat K n' (fun w => Tlat K (ep q a) f w) ω :=
        LibHeckeMul.hecke_mul_T K (ep q b) N0' n' hNb hcb _ (hT f hfT (ep q a)) ω

/-- **All Hecke operators commute.** -/
theorem comm_all : ∀ M m', m' + 1 ≤ M → ∀ n' (f : V × V → V), (∀ b ω, f (actC K (LibSL2Elem.e12 LibSL2Z.Z b) ω) = f ω) →
    ∀ ω, Tlat K m' (fun w => Tlat K n' f w) ω = Tlat K n' (fun w => Tlat K m' f w) ω
  | 0, _, h, _, _, _, _ => absurd h (Nat.not_succ_le_zero _)
  | M + 1, m', hM, n', f, hfT, ω => by
    have hT : ∀ g : V × V → V, (∀ b ω, g (actC K (LibSL2Elem.e12 LibSL2Z.Z b) ω) = g ω) → ∀ k b ω,
        Tlat K k g (actC K (LibSL2Elem.e12 LibSL2Z.Z b) ω) = Tlat K k g ω :=
      fun g hg k b ω => LibTlatTinv.tlat_Tinv K k g hg b ω
    cases m' with
    | zero =>
      rw [LibTlatOne.tlat_one, tlat_ext K n' _ _ (fun w => LibTlatOne.tlat_one K f w)]
    | succ m'' =>
      obtain ⟨p, hp, hpd⟩ := LibPrimePow.exists_prime_dvd (m'' + 2) (m'' + 2) (Nat.le_refl _)
        (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m'')))
      obtain ⟨q, eq⟩ : ∃ q, p = q + 2 := by
        cases p with
        | zero => exact absurd hp.1 (Nat.not_succ_le_zero 1)
        | succ p =>
          cases p with
          | zero => exact absurd hp.1 (Nat.lt_irrefl 1)
          | succ p => exact ⟨p, rfl⟩
      subst eq
      obtain ⟨a, Mm, hm, hMm⟩ := LibPrimePow.split_q hp (m'' + 2) (m'' + 2) (Nat.le_refl _)
        (Nat.succ_le_succ (Nat.zero_le _))
      obtain ⟨Mm', eMm⟩ := plus_one_of_pos (show 0 < Mm by
        cases Mm with
        | zero => exact absurd (hm.trans (Nat.mul_zero _)) (fun h => Nat.noConfusion h)
        | succ k => exact Nat.succ_le_succ (Nat.zero_le k))
      subst eMm
      have ha : 0 < a := by
        cases a with
        | zero =>
          rw [Nat.pow_zero, Nat.one_mul] at hm
          exact absurd (hm ▸ hpd) hMm
        | succ a => exact Nat.succ_le_succ (Nat.zero_le a)
      have hlt : Mm' + 1 ≤ M := by
        have h2 : 2 * (Mm' + 1) ≤ m'' + 2 := by
          rw [hm]
          apply Nat.mul_le_mul_right
          obtain ⟨a', ea⟩ := plus_one_of_pos ha
          subst ea
          rw [Nat.pow_succ]
          exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul 2).symm)
            (Nat.mul_le_mul (LibPrimePow.pow_pos (Nat.succ_le_succ (Nat.zero_le (q + 1))) a')
              (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le q))))
        have h3 : Mm' + 1 + 1 ≤ m'' + 2 := Nat.le_trans (by
          show Mm' + 1 + 1 ≤ 2 * (Mm' + 1)
          rw [show 2 * (Mm' + 1) = Mm' + 1 + (Mm' + 1) by lib_nat]
          exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le Mm')) _) h2
        exact Nat.le_of_succ_le_succ (Nat.le_trans h3 hM)
      have hMa : (ep q a + 1) * (Mm' + 1) = m'' + 1 + 1 := by rw [ep_spec, ← hm]
      have hca : cop (ep q a + 1) (Mm' + 1) := by rw [ep_spec]; exact LibPrimePow.cop_pow hp hMm a
      calc Tlat K (m'' + 1) (fun w => Tlat K n' f w) ω
          = Tlat K (ep q a) (fun w => Tlat K Mm' (fun v => Tlat K n' f v) w) ω :=
            (LibHeckeMul.hecke_mul_T K (ep q a) Mm' (m'' + 1) hMa hca _ (hT f hfT n') ω).symm
        _ = Tlat K (ep q a) (fun w => Tlat K n' (fun v => Tlat K Mm' f v) w) ω :=
            tlat_ext K _ _ _ (fun w => comm_all M Mm' hlt n' f hfT w) ω
        _ = Tlat K n' (fun w => Tlat K (ep q a) (fun v => Tlat K Mm' f v) w) ω :=
            comm_ppow K q hp a n' _ (hT f hfT Mm') ω
        _ = Tlat K n' (fun w => Tlat K (m'' + 1) f w) ω :=
            tlat_ext K _ _ _ (fun w => LibHeckeMul.hecke_mul_T K (ep q a) Mm' (m'' + 1) hMa hca f hfT w) ω

theorem comm_all_G0 (Nl m' n' : Nat) (f : V × V → V)
    (hf : ∀ γ, LibGamma0.G0 LibSL2Z.Z (Nl : Int) γ → ∀ ω, f (actC K γ ω) = f ω) (ω : V × V) :
    Tlat K m' (fun w => Tlat K n' f w) ω = Tlat K n' (fun w => Tlat K m' f w) ω :=
  comm_all K (m' + 1) m' (Nat.le_refl _) n' f (fun b ω => hf _ (LibGamma0.g0_e12 LibSL2Z.Z (Nl : Int) b) ω) ω

end LibTlatCommAll

#print axioms LibTlatCommAll.ep_spec
#print axioms LibTlatCommAll.plus_one_of_pos
#print axioms LibTlatCommAll.comm_ppow
#print axioms LibTlatCommAll.comm_all
#print axioms LibTlatCommAll.comm_all_G0
