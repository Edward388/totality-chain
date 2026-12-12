/-
  ns/CondHigh.lean — T37 G795-P, lemma P5c-k: the high-shell bound of the projected CN run from a good-step level and
  a bad-step pointwise bound, over an ordered field. With a marking s of the steps, the Agmon bracket
  b_t = Z(s_t) + A(s_t)/(K+2)² ≤ λ_g on good steps and ≤ M on bad steps:
      Σ_r χν q²|a_n|² ≤ 2·(Σ_r χν q²|a_0|² + (1 + η)h²ι²·108(2K+3)·E·(n·λ_g + #bad·M))
  (RunBudget.run_budget with B from BadSplit.budget_split and a constant bound on good steps). With #bad ≤ E_0/(hνλ)
  (CNBadCount) the bad part is h·E_0·M/(νλ)·(…): the whole bound is O(h) times data once M is cutoff-uniform —
  M on bad steps is OPEN_LEMMAS_NS.bad_step_palin.
    gsum_const, good_le, cond_high

  Lean 4 core plus ns/RunBudget, ns/BadSplit. Proofs by hand.
-/
import ns.RunBudget
import ns.BadSplit

namespace CondHigh
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceSobW CastZAdd WeightH2 LatticeSum
  LatticeBound LatticeStep LatticeStep2 LatticeSum2 LatticeBound2 LatticeTail4 ForceAgmon
  EnstGronwall LerayProj PlanarCN CNYoung TriadSum

variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

theorem gsum_const (g : Nat → R) (c : R) (hg : ∀ t, Le K O.toCone (g t) c) :
    ∀ n, Le K O.toCone (HighRec.gsum K g n) (K.mul (castN K n) c)
  | 0 => ⟨K.zero, O.nn_zero, by show K.add K.zero K.zero = K.mul K.zero c; lib_ring⟩
  | n + 1 => by
    refine le_trans' K O.toCone _ _ _ (Riccati.le_add K O.toCone _ _ _ _ (gsum_const g c hg n) (hg n))
      ⟨K.zero, O.nn_zero, ?_⟩
    show K.add (K.add (K.mul (castN K n) c) c) K.zero = K.mul (K.add K.one (castN K n)) c
    lib_ring

theorem good_le (s : Nat → Bool) (f : Nat → R) (lg : R) (hl : O.nn lg)
    (hg : ∀ t, s t = false → Le K O.toCone (f t) lg) (t : Nat) :
    Le K O.toCone (BadSplit.gg K s f t) lg := by
  cases hs : s t with
  | true => rw [BadSplit.gg_true K s f t hs]; exact ⟨lg, hl, K.zero_add _⟩
  | false => rw [BadSplit.gg_false K s f t hs]; exact hg t hs

variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **High shells from a good-step level λ_g and a bad-step bound M.** -/
theorem cond_high (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (Kc M' : Nat) (hKM : Kc + 1 ≤ M') (hM' : ∀ p, p ∈ l → nrm (kz p) ≤ M' + 1)
    (h ν ε η : R) (w χ νr κ : I → R) (a s : Nat → I → V3 R)
    (st : ∀ t r, StepV K h ν (w r) (a (t + 1) r) (a t r)
      (proj K (κ r) (kv K kz r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (s t) (s t) r)))
    (hκn : ∀ r, O.nn (κ r)) (hκ : ∀ r, K.mul (dot3 K (kv K kz r) (kv K kz r)) (κ r) = K.one)
    (hdiv : ∀ t p, dot3 K (s t p) (kv K kz p) = K.zero)
    (hνn : ∀ r, O.nn (νr r)) (hν : ∀ r, K.mul (νr r) (dot3 K (kv K kz r) (kv K kz r)) = K.one)
    (hχ : ∀ r, χ r = K.zero ∨ (χ r = K.one ∧ Le K O.toCone K.one (K.mul h (K.mul ν (w r)))))
    (hεη : K.mul ε η = K.one) (hε : O.nn ε) (hη : O.nn η) (n : Nat)
    (hn : Le K O.toCone (K.mul (K.add K.one K.one) (K.mul (castN K n) ε)) K.one)
    (E : R) (hEn : O.nn E) (hE : ∀ t, Le K O.toCone (lsum K (fun q => dot3 K (s t q) (s t q)) l) E)
    (hbn : ∀ t, O.nn (RunBudget.brk K inv l kz Kc (s t)))
    (mk : Nat → Bool) (lg M : R) (hl : O.nn lg)
    (hgood : ∀ t, mk t = false → Le K O.toCone (RunBudget.brk K inv l kz Kc (s t)) lg)
    (hbad : ∀ t, mk t = true → Le K O.toCone (RunBudget.brk K inv l kz Kc (s t)) M) :
    Le K O.toCone (lsum K (fun r => K.mul (K.mul (χ r) (νr r)) (K.mul (K.mul (K.mul h (K.mul ν (w r))) (K.mul h (K.mul ν (w r)))) (dot3 K (a n r) (a n r)))) l)
      (K.mul (K.add K.one K.one)
        (K.add (lsum K (fun r => K.mul (K.mul (χ r) (νr r)) (K.mul (K.mul (K.mul h (K.mul ν (w r))) (K.mul h (K.mul ν (w r)))) (dot3 K (a 0 r) (a 0 r)))) l)
          (K.mul (K.mul (K.add K.one η) (K.mul h h)) (K.mul (K.mul ι ι) (K.mul (RunBudget.cst K Kc)
            (K.mul E (K.add (K.mul (castN K n) lg) (K.mul (castN K (CNBadCount.bc mk n)) M)))))))) := by
  have hB : Le K O.toCone (HighRec.gsum K (fun t => RunBudget.brk K inv l kz Kc (s t)) n)
      (K.add (K.mul (castN K n) lg) (K.mul (castN K (CNBadCount.bc mk n)) M)) :=
    le_trans' K O.toCone _ _ _
      (BadSplit.budget_split K O mk (fun t => RunBudget.brk K inv l kz Kc (s t)) M hbad n)
      (Riccati.le_add K O.toCone _ _ _ _
        (gsum_const K O _ lg (good_le K O mk (fun t => RunBudget.brk K inv l kz Kc (s t)) lg hl hgood) n)
        (le_refl' K O.toCone _))
  exact RunBudget.run_budget K O inv mul_inv h10 l kz hd h1 ι Kc M' hKM hM' h ν ε η w χ νr κ a s st hκn hκ hdiv
    hνn hν hχ hεη hε hη n hn E _ hEn hE hbn hB

end CondHigh

#print axioms CondHigh.gsum_const
#print axioms CondHigh.good_le
#print axioms CondHigh.cond_high
