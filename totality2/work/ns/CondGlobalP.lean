/-
  ns/CondGlobalP.lean — T37 (goal G859c2-s6f, piece c): the conditional global enstrophy bound for the Galerkin
  scheme with a projected force, uniform in the truncation, over an ordered field. With b_t = 2hC·Z_t²
  (CondEnstP.bE), K₀(0) = 4ν³Z₀ + 2hν⁴A₀ and the single-step condition 4·b_t ≤ 4ν³:
    cond_globalP   for every T there is J with
                     J·4ν³ ≤ 4·Σ_{t<T} b_t     and     4ν³·Z_T ≤ 2^(J+1)·K₀(0),
  so a time-integrated budget Σ_{t<T} 2hC·Z_t² ≤ B bounds the enstrophy at time T by 2^(B/ν³ + 1)·K₀(0)/(4ν³),
  independently of the truncation: the discrete L²_t H¹ (Ladyzhenskaya–Prodi–Serrin type) criterion, without
  exponentials (GreedyCut.greedy, GreedyCut.count_T, PieceAllP.piece_allP).

  Lean 4 core plus ns/GreedyCut.
-/
import ns.GreedyCut

namespace CondGlobalP
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ModeCount CubeCount
  ForceUniform NormCompare EnstGalerkin LatticeSum AsumCubic EnstStep EnstGlobal BadCount CondEnstP EnstGronwall
  PieceEnstP

theorem le_ex {a b : Nat} (h : a ≤ b) : ∃ k, b = a + k := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    cases ih with
    | intro k e => exact ⟨k + 1, by rw [e]; rfl⟩

theorem lt_cancel : ∀ c m n : Nat, c + m < c + n → m < n
  | 0, m, n, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | c + 1, m, n, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact lt_cancel c m n (Nat.lt_of_succ_lt_succ h)

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **Conditional global bound**: J·4ν³ ≤ 4Σ_{t<T} b_t and 4ν³·Z_T ≤ 2^(J+1)·K₀(0) for some J. -/
theorem cond_globalP (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (u N : Nat → I → V3 R) (M : Nat) (hM1 : 1 ≤ M)
    (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (h ν : R) (hh : O.nn h) (hν : O.nn ν)
    (hs : ∀ t r, Step K h ν (wt K kz r) (u (t + 1) r) (u t r) (N t r))
    (hP : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)) l))
    (hc0 : cE K ν ≠ K.zero)
    (hsmall : ∀ t, Le K O.toCone (GreedyCut.q4 K (bE K h (TriClose.Cf K ι) (TriSum.Zf K l (wt K kz) u) t)) (cE K ν))
    (T : Nat) :
    ∃ J : Nat, Le K O.toCone (K.mul (castN K J) (cE K ν))
        (GreedyCut.q4 K (sumN K (bE K h (TriClose.Cf K ι) (TriSum.Zf K l (wt K kz) u)) T)) ∧
      Le K O.toCone (K.mul (cE K ν) (TriSum.Zf K l (wt K kz) u T))
        (K.mul (pwr K (K.add K.one K.one) (J + 1))
          (K0E K ν h (TriSum.Zf K l (wt K kz) u 0) (TriSum.Af K l (wt K kz) u 0))) := by
  have hb : ∀ t, O.nn (bE K h (TriClose.Cf K ι) (TriSum.Zf K l (wt K kz) u) t) := fun t =>
    O.nn_mul _ _ (O.nn_add _ _ hh hh) (O.nn_mul _ _ (TriClose.cf_nn K O ι) (O.nn_sq _))
  obtain ⟨J, len, hI⟩ := GreedyCut.greedy K O (cE K ν) _ hb hsmall T
  have cnt := GreedyCut.count_T K O (cE K ν) _ hb T J len hI
  obtain ⟨hA, hB, _, _, hE1, hE2⟩ := hI
  obtain ⟨k, e⟩ := le_ex hE1
  have hlt : cut len J + k < cut len J + len J := by
    have t := hE2
    rw [e] at t
    exact t
  have hk : k ≤ len J := Nat.le_of_lt (lt_cancel (cut len J) k (len J) hlt)
  have hB' : ∀ j, Le K O.toCone
      (K.add (sumN K (bE K h (TriClose.Cf K ι) (TriSum.Zf K l (wt K kz) (fun t => u (cut len j + t)))) (len j))
        (sumN K (bE K h (TriClose.Cf K ι) (TriSum.Zf K l (wt K kz) (fun t => u (cut len j + t)))) (len j)))
      (cE K ν) := fun j => hB j
  have pa := PieceAllP.piece_allP K O inv mul_inv h10 l kz hd h1 ι u N M hM1 hM h ν hh hν hs hP hc0 len hA hB' J k hk
  refine ⟨J, cnt, ?_⟩
  rw [e]
  exact pa

end Gen
end CondGlobalP

#print axioms CondGlobalP.le_ex
#print axioms CondGlobalP.lt_cancel
#print axioms CondGlobalP.cond_globalP
