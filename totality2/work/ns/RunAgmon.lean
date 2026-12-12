/-
  ns/RunAgmon.lean — T37 G795-P, lemma P5c-f: the high shells of a projected CN run with the Galerkin force, bounded by
  the initial high shells and the Agmon H^(-1) force budget, uniformly in the truncation, over an ordered field.
  For the run a_{t+1} = CN(a_t) with force P N(s_t, s_t) (s_t divergence-free midpoints), damped-mode weights V = χν
  (χ_r ∈ {0, 1}, χ_r = 1 only where hνw_r ≥ 1, ν_r|k_r|² = 1), a Young pair εη = 1 with 2nε ≤ 1:
      Σ_r χν q²|a_n|² ≤ 2·(Σ_r χν q²|a_0|² + Σ_{t<n} (1 + η)h²·ι²(Z(s_t) + A(s_t)/(K+2)²)·108(2K+3)·‖s_t‖²)
  (HighRun.high_run, the projection contraction LerayProj3.proj_le, ForceHm1Agmon.hm1_agmon at every step).
  The only quantity not controlled by the energy is Σ_t h²(1+η)·A(s_t)… — the budget of OPEN_LEMMAS_NS.bad_step_palin.
    gsum_mono, vf_le, run_agmon

  Lean 4 core plus ns/HighRun, ns/ForceHm1Agmon, ns/LerayProj3. Proofs by hand.
-/
import ns.HighRun
import ns.ForceHm1Agmon
import ns.LerayProj3

namespace RunAgmon
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceSobW CastZAdd WeightH2 LatticeSum
  LatticeBound LatticeStep LatticeStep2 LatticeSum2 LatticeBound2 LatticeTail4 ForceAgmon
  EnstGronwall LerayProj PlanarCN CNYoung TriadSum

variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

theorem gsum_mono (g g' : Nat → R) (h : ∀ t, Le K O.toCone (g t) (g' t)) :
    ∀ n, Le K O.toCone (HighRec.gsum K g n) (HighRec.gsum K g' n)
  | 0 => le_refl' K O.toCone _
  | n + 1 => Riccati.le_add K O.toCone _ _ _ _ (gsum_mono g g' h n) (h n)

/-- Σ χν|P N|² ≤ Σ ν|N|² -/
theorem vf_le (l : List I) (κ νr χ : I → R) (k Nv : I → V3 R)
    (hκn : ∀ r, O.nn (κ r)) (hκ : ∀ r, K.mul (dot3 K (k r) (k r)) (κ r) = K.one) (hνn : ∀ r, O.nn (νr r))
    (hχ : ∀ r, χ r = K.zero ∨ χ r = K.one) :
    Le K O.toCone (lsum K (fun r => K.mul (K.mul (χ r) (νr r)) (dot3 K (proj K (κ r) (k r) (Nv r)) (proj K (κ r) (k r) (Nv r)))) l)
      (lsum K (fun r => K.mul (νr r) (dot3 K (Nv r) (Nv r))) l) := by
  refine lsum_le2 K O.toCone _ _ (fun r => ?_) l
  cases hχ r with
  | inl h0 =>
    rw [h0, zero_mul', zero_mul']
    exact ⟨_, O.nn_mul _ _ (hνn r) (d3nn K O.toCone _), K.zero_add _⟩
  | inr h1 =>
    rw [h1, K.one_mul]
    exact le_mul_nn' K O.toCone (νr r) _ _ (hνn r) (LerayProj3.proj_le K O.toCone (κ r) (k r) (Nv r) (hκn r) (hκ r))

variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **High shells along the projected CN run, Agmon force budget.** -/
theorem run_agmon (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (Kc M : Nat) (hKM : Kc + 1 ≤ M) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (h ν ε η : R) (w χ νr κ : I → R) (a s : Nat → I → V3 R)
    (st : ∀ t r, StepV K h ν (w r) (a (t + 1) r) (a t r)
      (proj K (κ r) (kv K kz r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (s t) (s t) r)))
    (hκn : ∀ r, O.nn (κ r)) (hκ : ∀ r, K.mul (dot3 K (kv K kz r) (kv K kz r)) (κ r) = K.one)
    (hdiv : ∀ t p, dot3 K (s t p) (kv K kz p) = K.zero)
    (hνn : ∀ r, O.nn (νr r)) (hν : ∀ r, K.mul (νr r) (dot3 K (kv K kz r) (kv K kz r)) = K.one)
    (hχ : ∀ r, χ r = K.zero ∨ (χ r = K.one ∧ Le K O.toCone K.one (K.mul h (K.mul ν (w r)))))
    (hεη : K.mul ε η = K.one) (hε : O.nn ε) (hη : O.nn η) (n : Nat)
    (hn : Le K O.toCone (K.mul (K.add K.one K.one) (K.mul (castN K n) ε)) K.one) :
    Le K O.toCone (lsum K (fun r => K.mul (K.mul (χ r) (νr r)) (K.mul (K.mul (K.mul h (K.mul ν (w r))) (K.mul h (K.mul ν (w r)))) (dot3 K (a n r) (a n r)))) l)
      (K.mul (K.add K.one K.one)
        (K.add (lsum K (fun r => K.mul (K.mul (χ r) (νr r)) (K.mul (K.mul (K.mul h (K.mul ν (w r))) (K.mul h (K.mul ν (w r)))) (dot3 K (a 0 r) (a 0 r)))) l)
          (HighRec.gsum K (fun t => K.mul (K.mul (K.add K.one η) (K.mul h h)) (K.mul (K.mul ι ι)
            (K.mul (K.add (lsum K (fun p => K.mul (wt K kz p) (dot3 K (s t p) (s t p))) l)
                (K.mul (K.mul (iv K inv (Kc + 2)) (iv K inv (Kc + 2)))
                  (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (s t p) (s t p))) l)))
              (K.mul (K.add (K.mul (castN K 108) (castN K (Kc + 1))) (K.mul (castN K 108) (castN K (Kc + 2))))
                (lsum K (fun q => dot3 K (s t q) (s t q)) l))))) n))) := by
  have o := RatModel.nn_one' K O.toCone
  have hV : ∀ r, O.nn (K.mul (χ r) (νr r)) := fun r => by
    cases hχ r with
    | inl h0 => rw [h0, zero_mul']; exact O.nn_zero
    | inr h1 => rw [h1.1, K.one_mul]; exact hνn r
  have hq : ∀ r, K.mul (χ r) (νr r) = K.zero ∨ Le K O.toCone K.one (K.mul h (K.mul ν (w r))) := fun r => by
    cases hχ r with
    | inl h0 => exact Or.inl (by rw [h0, zero_mul'])
    | inr h1 => exact Or.inr h1.2
  have hr := HighRun.high_run K O h ν ε η w (fun r => K.mul (χ r) (νr r)) a
    (fun t r => proj K (κ r) (kv K kz r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (s t) (s t) r))
    st hεη hε hη hV hq l n hn
  refine le_trans' K O.toCone _ _ _ hr (Riccati.le_mul_left K O.toCone _ _ _ (O.nn_add _ _ o o)
    (Riccati.le_add K O.toCone _ _ _ _ (le_refl' K O.toCone _) (gsum_mono K O _ _ (fun t => ?_) n)))
  have c := (O.nn_mul _ _ (O.nn_add _ _ o hη) (O.nn_sq h))
  refine Riccati.le_mul_left K O.toCone _ _ _ c (le_trans' K O.toCone _ _ _
    (vf_le K O l κ νr χ (kv K kz) (fun r => Nl K l (TriadSparse.delta K kz) ι (kv K kz) (s t) (s t) r) hκn hκ hνn
      (fun r => (hχ r).elim Or.inl (fun h => Or.inr h.1))) ?_)
  exact ForceHm1Agmon.hm1_agmon K O inv mul_inv h10 l kz hd h1 ι (s t) (s t) Kc M hKM hM νr (hdiv t) hνn hν

end RunAgmon

#print axioms RunAgmon.gsum_mono
#print axioms RunAgmon.vf_le
#print axioms RunAgmon.run_agmon
