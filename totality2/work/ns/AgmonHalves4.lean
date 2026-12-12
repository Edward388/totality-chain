/-
  ns/AgmonHalves4.lean — T37 cycle 230 (goal G2b): the boundary shell K in the high half, and local continuation
  with every mode accounted for.

  Lean 4 core plus ns/AgmonHalves3, ns/LocalContSobolev, ns/LocalContAgmon, lib/RingTac.
    u_sq_le         u_K² ≤ u_K                               (u_K = 1/(K + 1) ≤ 1)
    high_weights0   ω ≤ u_n⁴ on shells n ≥ K  ⇒  Σ_{j<M} Σ_{shell K+j} ω ≤ 26(u_K + u_K)
    split_52_104    X_L² ≤ 26kZ, X_H² ≤ 26(w + w)P  ⇒  X² ≤ 52kZ + 104Pw
    local_cont_lattice   local_cont_agmon with a = 52, b = 104 and the two halves as hypotheses: low shells
                    n < K, high shells n ≥ K — the split K covers every mode.
-/
import ns.AgmonHalves3

namespace AgmonHalves4
open DetChain NSChain LibRing LibCS LibGron LibOF Basel AgmonHalves AgmonHalves2 LocalContAgmon LocalContSobolev
  SerrinDiscrete SerrinSum SerrinRun SerrinAgmon LocalCont

variable {R : Type} (K : CRing R) {I : Type}

theorem u_sq_le (P : Cone K) (u : Nat → R) (hu : ∀ n, K.mul (cN K (n + 1)) (u n) = K.one) (n : Nat) :
    Le K P (K.mul (u n) (u n)) (u n) := by
  -- u − u² = u·(1 − u) = u·(cN n · u) since (cN n + 1) u = 1
  refine ⟨K.mul (cN K n) (K.mul (u n) (u n)), P.nn_mul _ _ (cN_nn K P (one_nn K P) n) (P.nn_sq _), ?_⟩
  have h := hu n
  have c : cN K (n + 1) = K.add (cN K n) K.one := rfl
  rw [c] at h
  calc K.add (K.mul (u n) (u n)) (K.mul (cN K n) (K.mul (u n) (u n)))
      = K.mul (u n) (K.mul (K.add (cN K n) K.one) (u n)) := by lib_ring
    _ = u n := by rw [h]; lib_ring

/-- **High shells from K.** -/
theorem high_weights0 (P : Cone K) (u : Nat → R) (hu : ∀ n, K.mul (cN K (n + 1)) (u n) = K.one)
    (shell : Nat → List I) (ω : I → R) (Kk M : Nat)
    (hlen : ∀ n, (shell n).length ≤ 26 * ((n + 1) * (n + 1)))
    (hw : ∀ n i, List.Mem i (shell n) → Le K P (ω i) (K.mul (K.mul (u n) (u n)) (K.mul (u n) (u n)))) :
    Le K P (sumN K (fun j => lsum K ω (shell (Kk + j))) (M + 1)) (K.mul (cN K 26) (K.add (u Kk) (u Kk))) := by
  -- shell Kk alone ≤ 26 u_K², the rest is high_weights
  have b0 := shell_bound K P shell ω Kk _ (P.nn_mul _ _ (P.nn_sq _) (P.nn_sq _)) (hlen Kk) (hw Kk)
  rw [show K.mul (cN K 26) (K.mul (K.mul (cN K (Kk + 1)) (cN K (Kk + 1)))
        (K.mul (K.mul (u Kk) (u Kk)) (K.mul (u Kk) (u Kk))))
      = K.mul (cN K 26) (K.mul (K.mul (K.mul (cN K (Kk + 1)) (u Kk)) (K.mul (cN K (Kk + 1)) (u Kk))) (K.mul (u Kk) (u Kk)))
      by lib_ring, hu Kk] at b0
  have rest := high_weights K P u hu shell ω Kk M hlen hw
  -- Σ_{j<M+1} f(Kk + j) = f(Kk) + Σ_{j<M} f(Kk + j + 1)
  have shift : ∀ M, sumN K (fun j => lsum K ω (shell (Kk + j))) (M + 1)
      = K.add (lsum K ω (shell Kk)) (sumN K (fun j => lsum K ω (shell (Kk + j + 1))) M) := by
    intro M; induction M with
    | zero => show K.add K.zero (lsum K ω (shell (Kk + 0))) = K.add (lsum K ω (shell Kk)) K.zero; rw [Nat.add_zero]; lib_ring
    | succ M ih =>
      show K.add (sumN K (fun j => lsum K ω (shell (Kk + j))) (M + 1)) (lsum K ω (shell (Kk + (M + 1))))
        = K.add (lsum K ω (shell Kk)) (K.add (sumN K (fun j => lsum K ω (shell (Kk + j + 1))) M) (lsum K ω (shell (Kk + M + 1))))
      rw [ih, show Kk + (M + 1) = Kk + M + 1 from rfl]; lib_ring
  rw [shift]
  have s := Riccati.le_add K P _ _ _ _ b0 rest
  have uu := Riccati.le_mul_left K P (cN K 26) _ _ (cN_nn K P (one_nn K P) 26) (u_sq_le K P u hu Kk)
  refine le_trans' K P _ _ _ s ?_
  refine le_trans' K P _ _ _ (Riccati.le_add K P _ _ _ _ (le_trans' K P _ _ _ ⟨K.zero, P.nn_zero, by lib_ring⟩ uu)
    (le_refl' K P (K.mul (cN K 26) (u Kk)))) ⟨K.zero, P.nn_zero, by lib_ring⟩

/-- **The split with every mode.** -/
theorem split_52_104 (P : Pos K) (XL XH k w Z Pp : R)
    (hL : le K P (K.mul XL XL) (K.mul (K.mul (c26 K) k) Z))
    (hH : le K P (K.mul XH XH) (K.mul (K.mul (c26 K) (K.add w w)) Pp)) :
    le K P (K.mul (K.add XL XH) (K.add XL XH))
      (K.add (K.mul (c52 K) (K.mul k Z)) (K.mul (K.add (c52 K) (c52 K)) (K.mul Pp w))) := by
  have a := Agmon.agmon K (toCone K P) XL XH (K.mul (c26 K) k) (K.mul (c26 K) (K.add w w)) Z Pp
    (Le_of_le K P _ _ (by show le K P (K.mul XL XL) _; exact hL))
    (Le_of_le K P _ _ (by show le K P (K.mul XH XH) _; exact hH))
  have l := le_of_Le K P _ _ a
  unfold le at l ⊢
  rw [c52_eq]
  have e : sub K (K.add (K.mul (K.add (c26 K) (c26 K)) (K.mul k Z))
        (K.mul (K.add (K.add (c26 K) (c26 K)) (K.add (c26 K) (c26 K))) (K.mul Pp w)))
        (K.mul (K.add XL XH) (K.add XL XH))
      = sub K (K.add (K.add (K.mul (K.mul (c26 K) k) Z) (K.mul (K.mul (c26 K) k) Z))
          (K.add (K.mul (K.mul (c26 K) (K.add w w)) Pp) (K.mul (K.mul (c26 K) (K.add w w)) Pp)))
          (SumCS.sq K (K.add XL XH)) := by unfold SumCS.sq; lib_ring
  rw [e]; exact l

/-- **Local continuation, every mode in one of the halves.** -/
theorem local_cont_lattice (P : Pos K) (F : OF K P) (Z r s XL XH kc w : Nat → R) (h c ν M q q1 : R)
    (hh : P.nn h) (hν : P.nn ν)
    (hν0 : K.add ν ν ≠ K.zero) (hhν : K.mul h ν ≠ K.zero) (hr : ∀ k, K.mul (r k) (r k) = Z k)
    (step : ∀ k, le K P (Z (k + 1))
      (K.add (Z k) (K.mul h (sub K (K.mul (K.mul (K.mul c (K.add (XL k) (XH k))) (r k)) (s k))
        (K.mul ν (K.mul (s k) (s k)))))))
    (hM : P.nn M)
    (hkw : ∀ k, K.mul (K.add (kc k) K.one) (w k) = K.one)
    (h1 : ∀ k, le K P (K.mul (K.mul (kc k) (kc k)) (Z k)) (K.mul (s k) (s k)))
    (h2 : ∀ k, le K P (K.mul (s k) (s k)) (K.mul (K.mul (K.add (kc k) K.one) (K.add (kc k) K.one)) (Z k)))
    (hL : ∀ k, le K P (K.mul (XL k) (XL k)) (K.mul (K.mul (c26 K) (kc k)) (Z k)))
    (hH : ∀ k, le K P (K.mul (XH k) (XH k)) (K.mul (K.mul (c26 K) (K.add (w k) (w k))) (K.mul (s k) (s k))))
    (hq : P.nn q) (hq0 : q ≠ K.zero) (hq1 : le K P q1 K.one) (hq10 : sub K K.one q1 ≠ K.zero)
    (hM0 : le K P (Z 0) (K.mul M (sub K K.one q1))) (Nmax : Nat)
    (hα : ∀ N, N ≤ Nmax → le K P (alpha K P F h ν
      (K.add (K.add (K.mul (c52 K) (c52 K)) (K.mul (c52 K) (c52 K)))
        (K.add (K.mul (K.add (c52 K) (c52 K)) (K.add (c52 K) (c52 K))) (K.mul (K.add (c52 K) (c52 K)) (K.add (c52 K) (c52 K)))))
      M (Z 0) N) (K.mul q q))
    (hβ : ∀ N, N ≤ Nmax → le K P (K.mul (amp K P F h c ν)
      (K.add (beta K P F h c ν
        (K.add (K.add (K.mul (c52 K) (c52 K)) (K.mul (c52 K) (c52 K)))
          (K.add (K.mul (K.add (c52 K) (c52 K)) (K.add (c52 K) (c52 K))) (K.mul (K.add (c52 K) (c52 K)) (K.add (c52 K) (c52 K)))))
        M N) q)) q1) :
    ∀ N, N ≤ Nmax → le K P (Z N) M :=
  local_cont_agmon K P F Z r s (fun k => K.add (XL k) (XH k)) kc w h c ν (c52 K) (K.add (c52 K) (c52 K)) M q q1
    hh hν hν0 hhν hr step hM hkw h1 h2
    (fun k => split_52_104 K P (XL k) (XH k) (kc k) (w k) (Z k) (K.mul (s k) (s k)) (hL k) (hH k))
    hq hq0 hq1 hq10 hM0 Nmax hα hβ

end AgmonHalves4

#print axioms AgmonHalves4.u_sq_le
#print axioms AgmonHalves4.high_weights0
#print axioms AgmonHalves4.split_52_104
#print axioms AgmonHalves4.local_cont_lattice
