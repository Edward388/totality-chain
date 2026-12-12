/-
  ns/PieceAllP.lean — T37 (goal G859c2-s6f, piece a): the enstrophy bound at every time of every budget piece, for
  the Galerkin scheme with a projected force, uniform in the truncation, over an ordered field. With the cut times
  σ_{j+1} = σ_j + n_j (n_j ≥ 1) of ns/PieceEnstP and the piece budgets 2·Σ_{σ_j ≤ t < σ_{j+1}} 2hC·Z_t² ≤ 4ν³:
    sum_mono    m ≤ n, f ≥ 0  ⇒  Σ_{t<m} f_t ≤ Σ_{t<n} f_t
    inside_P    m ≤ n_j  ⇒  4ν³·Z_{σ_j + m} ≤ 2·K₀(σ_j)       (CondEnstP on the shifted run, partial budget)
    piece_allP  m ≤ n_j  ⇒  4ν³·Z_{σ_j + m} ≤ 2^(j+1)·K₀(0)    (with PieceEnstP.piece_chainP)
  so every time t < σ_J is covered: Z_t ≤ 2^J·K₀(0)/(2ν³).

  Lean 4 core plus ns/PieceEnstP.
-/
import ns.PieceEnstP

namespace PieceAllP
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ModeCount CubeCount
  ForceUniform NormCompare EnstGalerkin LatticeSum AsumCubic EnstStep EnstGlobal BadCount CondEnstP EnstGronwall
  PieceEnstP

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

/-- **Σ_{t<m} f ≤ Σ_{t<n} f** for m ≤ n and f ≥ 0 (induction on the order, no propext). -/
theorem sum_mono (f : Nat → R) (hf : ∀ t, O.nn (f t)) (m n : Nat) (h : m ≤ n) :
    Le K O.toCone (sumN K f m) (sumN K f n) := by
  induction h with
  | refl => exact le_refl' K O.toCone _
  | step _ ih =>
    exact le_trans' K O.toCone _ _ _ ih ⟨f _, hf _, rfl⟩

include mul_inv h10 in
/-- **Inside a piece**: 4ν³·Z_{s+m} ≤ 2·K₀(s) for m ≤ n when the piece [s, s + n) has the budget. -/
theorem inside_P (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (u N : Nat → I → V3 R) (M : Nat) (hM1 : 1 ≤ M)
    (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (h ν : R) (hh : O.nn h) (hν : O.nn ν)
    (hs : ∀ t r, Step K h ν (wt K kz r) (u (t + 1) r) (u t r) (N t r))
    (hP : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)) l))
    (hc0 : cE K ν ≠ K.zero) (s n : Nat)
    (hB : Le K O.toCone
      (K.add (sumN K (bE K h (TriClose.Cf K ι) (TriSum.Zf K l (wt K kz) (fun t => u (s + t)))) n)
        (sumN K (bE K h (TriClose.Cf K ι) (TriSum.Zf K l (wt K kz) (fun t => u (s + t)))) n))
      (cE K ν)) (m : Nat) (hm : m ≤ n) :
    Le K O.toCone (K.mul (cE K ν) (TriSum.Zf K l (wt K kz) (fun t => u (s + t)) m))
      (K.add (K0E K ν h (TriSum.Zf K l (wt K kz) (fun t => u (s + t)) 0) (TriSum.Af K l (wt K kz) (fun t => u (s + t)) 0))
        (K0E K ν h (TriSum.Zf K l (wt K kz) (fun t => u (s + t)) 0) (TriSum.Af K l (wt K kz) (fun t => u (s + t)) 0))) := by
  have hb : ∀ t, O.nn (bE K h (TriClose.Cf K ι) (TriSum.Zf K l (wt K kz) (fun t => u (s + t))) t) := fun t =>
    O.nn_mul _ _ (O.nn_add _ _ hh hh) (O.nn_mul _ _ (TriClose.cf_nn K O ι) (O.nn_sq _))
  have mo := sum_mono K O _ hb m n hm
  have hBm := le_trans' K O.toCone _ _ _ (le_add' K O.toCone _ _ _ _ mo mo) hB
  have hs' : ∀ t r, Step K h ν (wt K kz r) ((fun t => u (s + t)) (t + 1) r) ((fun t => u (s + t)) t r)
      ((fun t => N (s + t)) t r) := fun t r => hs (s + t) r
  exact cond_enstP K O inv mul_inv h10 l kz hd h1 ι (fun t => u (s + t)) (fun t => N (s + t)) M hM1 hM h ν hh hν hs'
    (fun t => hP (s + t)) hc0 m hBm

include mul_inv h10 in
/-- **Every time of piece j**: 4ν³·Z_{σ_j + m} ≤ 2^(j+1)·K₀(0) for m ≤ n_j. -/
theorem piece_allP (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (u N : Nat → I → V3 R) (M : Nat) (hM1 : 1 ≤ M)
    (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (h ν : R) (hh : O.nn h) (hν : O.nn ν)
    (hs : ∀ t r, Step K h ν (wt K kz r) (u (t + 1) r) (u t r) (N t r))
    (hP : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)) l))
    (hc0 : cE K ν ≠ K.zero) (len : Nat → Nat) (hlen : ∀ j, 1 ≤ len j)
    (hB : ∀ j, Le K O.toCone
      (K.add (sumN K (bE K h (TriClose.Cf K ι) (TriSum.Zf K l (wt K kz) (fun t => u (cut len j + t)))) (len j))
        (sumN K (bE K h (TriClose.Cf K ι) (TriSum.Zf K l (wt K kz) (fun t => u (cut len j + t)))) (len j)))
      (cE K ν)) (j m : Nat) (hm : m ≤ len j) :
    Le K O.toCone (K.mul (cE K ν) (TriSum.Zf K l (wt K kz) u (cut len j + m)))
      (K.mul (pwr K (K.add K.one K.one) (j + 1))
        (K0E K ν h (TriSum.Zf K l (wt K kz) u 0) (TriSum.Af K l (wt K kz) u 0))) := by
  have ins := inside_P K O inv mul_inv h10 l kz hd h1 ι u N M hM1 hM h ν hh hν hs hP hc0 (cut len j) (len j) (hB j) m hm
  have ch := piece_chainP K O inv mul_inv h10 l kz hd h1 ι u N M hM1 hM h ν hh hν hs hP hc0 len hlen hB j
  have ch2 := le_add' K O.toCone _ _ _ _ ch ch
  refine le_trans' K O.toCone _ _ _ ins (le_trans' K O.toCone _ _ _ ch2 (SumGronwall.le_eq K O _ _ ?_))
  show _ = K.mul (K.mul (K.add K.one K.one) (pwr K (K.add K.one K.one) j)) _
  generalize pwr K (K.add K.one K.one) j = P
  generalize K0E K ν h (TriSum.Zf K l (wt K kz) u 0) (TriSum.Af K l (wt K kz) u 0) = X
  lib_ring

end Gen
end PieceAllP

#print axioms PieceAllP.sum_mono
#print axioms PieceAllP.inside_P
#print axioms PieceAllP.piece_allP
