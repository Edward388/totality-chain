/-
  ns/RunBudget.lean — T37 G795-P, lemma P5c-g: the high-shell bound of the projected CN run in closed form, given
  the energy bound ‖s_t‖² ≤ E at every step and a time budget for the Agmon bracket, over an ordered field:
      Σ_t (Z(s_t) + A(s_t)/(K+2)²) ≤ B   ⇒
      Σ_r χν q²|a_n|² ≤ 2·(Σ_r χν q²|a_0|² + (1 + η)h²·ι²·108(2K+3)·E·B)
  (RunAgmon.run_agmon and a scaling of the step sum). B is the only input not supplied by the energy identity:
  it is the budget of OPEN_LEMMAS_NS.bad_step_palin.
    brk, cst, term_le, gsum_scale, run_budget

  Lean 4 core plus ns/RunAgmon. Proofs by hand.
-/
import ns.RunAgmon

namespace RunBudget
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceSobW CastZAdd WeightH2 LatticeSum
  LatticeBound LatticeStep LatticeStep2 LatticeSum2 LatticeBound2 LatticeTail4 ForceAgmon
  EnstGronwall LerayProj PlanarCN CNYoung TriadSum

variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

/-- the Agmon bracket Z(s) + A(s)/(K+2)² -/
def brk (inv : R → R) (l : List I) (kz : I → Mode) (Kc : Nat) (s : I → V3 R) : R :=
  K.add (lsum K (fun p => K.mul (wt K kz p) (dot3 K (s p) (s p))) l)
    (K.mul (K.mul (iv K inv (Kc + 2)) (iv K inv (Kc + 2)))
      (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (s p) (s p))) l))

/-- the lattice constant 108(K+1) + 108(K+2) -/
def cst (Kc : Nat) : R :=
  K.add (K.mul (castN K 108) (castN K (Kc + 1))) (K.mul (castN K 108) (castN K (Kc + 2)))

theorem term_le (c1 c2 c3 f e E : R) (h1 : O.nn c1) (h2 : O.nn c2) (h3 : O.nn c3) (hf : O.nn f)
    (he : Le K O.toCone e E) :
    Le K O.toCone (K.mul c1 (K.mul c2 (K.mul f (K.mul c3 e)))) (K.mul c1 (K.mul c2 (K.mul c3 (K.mul E f)))) := by
  have q : K.mul c1 (K.mul c2 (K.mul c3 (K.mul E f))) = K.mul c1 (K.mul c2 (K.mul f (K.mul c3 E))) := by lib_ring
  rw [q]
  exact Riccati.le_mul_left K O.toCone c1 _ _ h1 (Riccati.le_mul_left K O.toCone c2 _ _ h2
    (Riccati.le_mul_left K O.toCone f _ _ hf (Riccati.le_mul_left K O.toCone c3 _ _ h3 he)))

theorem gsum_scale (c1 c2 c3 E : R) (f e : Nat → R) (h1 : O.nn c1) (h2 : O.nn c2) (h3 : O.nn c3)
    (hf : ∀ t, O.nn (f t)) (he : ∀ t, Le K O.toCone (e t) E) :
    ∀ n, Le K O.toCone (HighRec.gsum K (fun t => K.mul c1 (K.mul c2 (K.mul (f t) (K.mul c3 (e t))))) n)
      (K.mul c1 (K.mul c2 (K.mul c3 (K.mul E (HighRec.gsum K f n)))))
  | 0 => ⟨K.zero, O.nn_zero, by
      show K.add K.zero K.zero = K.mul c1 (K.mul c2 (K.mul c3 (K.mul E K.zero)))
      lib_ring⟩
  | n + 1 => by
    have s := Riccati.le_add K O.toCone _ _ _ _ (gsum_scale c1 c2 c3 E f e h1 h2 h3 hf he n)
      (term_le K O c1 c2 c3 (f n) (e n) E h1 h2 h3 (hf n) (he n))
    refine le_trans' K O.toCone _ _ _ s ⟨K.zero, O.nn_zero, ?_⟩
    show K.add (K.add (K.mul c1 (K.mul c2 (K.mul c3 (K.mul E (HighRec.gsum K f n)))))
        (K.mul c1 (K.mul c2 (K.mul c3 (K.mul E (f n)))))) K.zero
      = K.mul c1 (K.mul c2 (K.mul c3 (K.mul E (K.add (HighRec.gsum K f n) (f n)))))
    lib_ring

variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **High shells of the projected CN run, closed form: energy E, bracket budget B.** -/
theorem run_budget (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (Kc M : Nat) (hKM : Kc + 1 ≤ M) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (h ν ε η : R) (w χ νr κ : I → R) (a s : Nat → I → V3 R)
    (st : ∀ t r, StepV K h ν (w r) (a (t + 1) r) (a t r)
      (proj K (κ r) (kv K kz r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (s t) (s t) r)))
    (hκn : ∀ r, O.nn (κ r)) (hκ : ∀ r, K.mul (dot3 K (kv K kz r) (kv K kz r)) (κ r) = K.one)
    (hdiv : ∀ t p, dot3 K (s t p) (kv K kz p) = K.zero)
    (hνn : ∀ r, O.nn (νr r)) (hν : ∀ r, K.mul (νr r) (dot3 K (kv K kz r) (kv K kz r)) = K.one)
    (hχ : ∀ r, χ r = K.zero ∨ (χ r = K.one ∧ Le K O.toCone K.one (K.mul h (K.mul ν (w r)))))
    (hεη : K.mul ε η = K.one) (hε : O.nn ε) (hη : O.nn η) (n : Nat)
    (hn : Le K O.toCone (K.mul (K.add K.one K.one) (K.mul (castN K n) ε)) K.one)
    (E B : R) (hEn : O.nn E) (hE : ∀ t, Le K O.toCone (lsum K (fun q => dot3 K (s t q) (s t q)) l) E)
    (hbn : ∀ t, O.nn (brk K inv l kz Kc (s t)))
    (hB : Le K O.toCone (HighRec.gsum K (fun t => brk K inv l kz Kc (s t)) n) B) :
    Le K O.toCone (lsum K (fun r => K.mul (K.mul (χ r) (νr r)) (K.mul (K.mul (K.mul h (K.mul ν (w r))) (K.mul h (K.mul ν (w r)))) (dot3 K (a n r) (a n r)))) l)
      (K.mul (K.add K.one K.one)
        (K.add (lsum K (fun r => K.mul (K.mul (χ r) (νr r)) (K.mul (K.mul (K.mul h (K.mul ν (w r))) (K.mul h (K.mul ν (w r)))) (dot3 K (a 0 r) (a 0 r)))) l)
          (K.mul (K.mul (K.add K.one η) (K.mul h h)) (K.mul (K.mul ι ι) (K.mul (cst K Kc) (K.mul E B)))))) := by
  have o := RatModel.nn_one' K O.toCone
  have c1 : O.nn (K.mul (K.add K.one η) (K.mul h h)) := O.nn_mul _ _ (O.nn_add _ _ o hη) (O.nn_sq h)
  have c2 : O.nn (K.mul ι ι) := O.nn_sq ι
  have c3 : O.nn (cst K Kc) := O.nn_add _ _
    (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 108) (RatModel.nn_cast K O.toCone _))
    (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 108) (RatModel.nn_cast K O.toCone _))
  have hr := RunAgmon.run_agmon K O inv mul_inv h10 l kz hd h1 ι Kc M hKM hM h ν ε η w χ νr κ a s st hκn hκ hdiv
    hνn hν hχ hεη hε hη n hn
  have g := gsum_scale K O _ _ (cst K Kc) E (fun t => brk K inv l kz Kc (s t))
    (fun t => lsum K (fun q => dot3 K (s t q) (s t q)) l) c1 c2 c3 hbn hE n
  have gB := Riccati.le_mul_left K O.toCone _ _ _ c1 (Riccati.le_mul_left K O.toCone _ _ _ c2
    (Riccati.le_mul_left K O.toCone _ _ _ c3 (Riccati.le_mul_left K O.toCone E _ _ hEn hB)))
  exact le_trans' K O.toCone _ _ _ hr (Riccati.le_mul_left K O.toCone _ _ _ (O.nn_add _ _ o o)
    (Riccati.le_add K O.toCone _ _ _ _ (le_refl' K O.toCone _) (le_trans' K O.toCone _ _ _ g gB)))

end RunBudget

#print axioms RunBudget.term_le
#print axioms RunBudget.gsum_scale
#print axioms RunBudget.run_budget
