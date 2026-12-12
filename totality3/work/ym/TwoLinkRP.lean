/-
  ym/TwoLinkRP — T45C-g7c step 1: reflection positivity across one reflection plane for two links, for every Haar
  integral h of a gauge group (polynomial model).  With P(X) a polynomial in the first matrix, its copies on the links 0
  and 1 (the reflection exchanges the two links):
    copy_eq     ∫ P(Y) = ∫ P(X)                                   (HaarSwap)
    two_rp      ∫ P(X) P(Y) = (∫ P(X))²                           (HaarGenI.integN_indep)
    gram_rp     ∫ Σ_k c_k (F g_k)(X) (F g_k)(Y) ≥ 0 for c_k ≥ 0   (a Gram crossing kernel)
  Lean 4 core only, no axioms.
-/
import ym.HaarSwap
import ym.TraceRP
import ym.HaarGenE

namespace TwoLinkRP

theorem sne (m : Nat) : m + 1 ≠ 0 := fun e => Nat.noConfusion e


open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP HaarGenI HaarGenJ HaarGenS

theorem evMono_on (σ σ' : Nat → Q) : ∀ m : List Nat, (∀ v, v ∈ m → σ v = σ' v) → evMono σ m = evMono σ' m
  | [], _ => rfl
  | v :: m, h => by
    show mulQ (σ v) (evMono σ m) = mulQ (σ' v) (evMono σ' m)
    rw [h v (List.Mem.head _), evMono_on σ σ' m (fun w hw => h w (List.Mem.tail _ hw))]

theorem evP_on (σ σ' : Nat → Q) : ∀ p : MP, (∀ t, t ∈ p → ∀ v, v ∈ t.2 → σ v = σ' v) → evP σ p = evP σ' p
  | [], _ => rfl
  | (c, m) :: r, h => by
    show addQ (mulQ c (evMono σ m)) (evP σ r) = addQ (mulQ c (evMono σ' m)) (evP σ' r)
    rw [evMono_on σ σ' m (h (c, m) (List.Mem.head _)), evP_on σ σ' r (fun t ht => h t (List.Mem.tail _ ht))]

theorem only_mul (N : Nat) (p q : MP) (hp : OnlyX N p) (hq : OnlyX N q) : OnlyX N (mpMul p q) :=
  fun t ht v hv => Nat.ble_eq_true_of_le (MPIdent.vl_mul (fun t ht v hv => Nat.le_of_ble_eq_true (hq t ht v hv))
    (fun t ht v hv => Nat.le_of_ble_eq_true (hp t ht v hv)) t ht v hv)

theorem disj : Factor.disjM [true, false] [false, true] :=
  ⟨fun e => Bool.noConfusion e.2, fun e => Bool.noConfusion e.1, trivial⟩

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

/-- the exchange of the two links carries the copy on link 0 to the copy on link 1 -/
theorem copy_swap (P : MP) (hP : OnlyX G.N P) :
    PEq (HaarSwap.swapP (2 * G.N * G.N) (shiftB G 0 P)) (shiftB G 1 P) := fun ρ => by
  rw [HaarSwap.ev_swapP]
  show evP (fun v => ρ (HaarSwap.sw (2 * G.N * G.N) v)) (shiftUp (0 * (2 * G.N * G.N)) P) =
    evP ρ (shiftUp (1 * (2 * G.N * G.N)) P)
  rw [evP_up, evP_up]
  exact evP_on _ _ P (fun t ht v hv => by
    rw [Nat.zero_mul, Nat.one_mul]
    show ρ (HaarSwap.sw (2 * G.N * G.N) v) = ρ (v + 2 * G.N * G.N)
    rw [HaarSwap.sw_lo _ v (Nat.le_of_ble_eq_true (hP t ht v hv))])

include hh in
theorem copy_eq (P : MP) (hP : OnlyX G.N P) : integN G h 2 (shiftB G 1 P) = integN G h 2 (shiftB G 0 P) := by
  rw [← integN_peq G h hh 2 _ _ (copy_swap G P hP), HaarSwap.integN2_swap]

theorem len2 {c : List (Nat → Q)} (hc : c.length = 2) : ∃ σ τ, c = [σ, τ] := by
  cases c with
  | nil => exact (sne 1 hc.symm).elim
  | cons σ c =>
    cases c with
    | nil => exact (sne 0 (Nat.succ.inj hc).symm).elim
    | cons τ c =>
      cases c with
      | nil => exact ⟨σ, τ, rfl⟩
      | cons _ _ => exact (sne _ (Nat.succ.inj (Nat.succ.inj hc))).elim

theorem dep0 (P : MP) (hP : OnlyX G.N P) : depOnN 2 [true, false] (evC G.N (shiftB G 0 P)) := fun c c' hc hc' a => by
  obtain ⟨σ, τ, rfl⟩ := len2 hc
  obtain ⟨σ', τ', rfl⟩ := len2 hc'
  have e : σ = σ' := Option.some.inj (a 0 rfl)
  rw [evC_shiftB0 G P hP, evC_shiftB0 G P hP, e]

theorem dep1 (P : MP) (hP : OnlyX G.N P) : depOnN 2 [false, true] (evC G.N (shiftB G 1 P)) := fun c c' hc hc' a => by
  obtain ⟨σ, τ, rfl⟩ := len2 hc
  obtain ⟨σ', τ', rfl⟩ := len2 hc'
  have e : τ = τ' := Option.some.inj (a 1 rfl)
  show evC G.N (shiftB G (0 + 1) P) (σ :: [τ]) = evC G.N (shiftB G (0 + 1) P) (σ' :: [τ'])
  rw [evC_shiftB_cons, evC_shiftB_cons, evC_shiftB0 G P hP, evC_shiftB0 G P hP, e]

include hh in
/-- **the two-link reflection form of a single polynomial is a square** -/
theorem two_rp (P : MP) (hP : OnlyX G.N P) :
    integN G h 2 (mpMul (shiftB G 0 P) (shiftB G 1 P)) =
      mulQ (integN G h 2 (shiftB G 0 P)) (integN G h 2 (shiftB G 0 P)) := by
  rw [integN_indep G h hh 2 [true, false] [false, true] _ _ rfl rfl disj (dep0 G P hP) (dep1 G P hP), copy_eq G h hh P hP]

/-- the crossing form Σ_k c_k (F g_k)(X) (F g_k)(Y) -/
def gramP (F : MP) : List (Q × MP) → MP
  | [] => []
  | (c, g) :: L => mpAdd (mpScale c [] (mpMul (shiftB G 0 (mpMul F g)) (shiftB G 1 (mpMul F g)))) (gramP F L)

include hh in
/-- **reflection positivity of a Gram crossing kernel with nonnegative coefficients, two links** -/
theorem gram_rp (F : MP) (hF : OnlyX G.N F) :
    ∀ L : List (Q × MP), (∀ p, p ∈ L → NN p.1 ∧ OnlyX G.N p.2) → NN (integN G h 2 (gramP G F L))
  | [], _ => TraceRP.posQ.nn_zero
  | (c, g) :: L, hL => by
    have hc := hL (c, g) (List.Mem.head _)
    show NN (integN G h 2 (mpAdd _ _))
    rw [integN_app, integN_scale, two_rp G h hh _ (only_mul G.N F g hF hc.2)]
    exact TraceRP.posQ.nn_add _ _ (TraceRP.posQ.nn_mul _ _ hc.1 (TraceRP.posQ.nn_sq _))
      (gram_rp F hF L (fun p hp => hL p (List.Mem.tail _ hp)))

end

end TwoLinkRP

#print axioms TwoLinkRP.only_mul
#print axioms TwoLinkRP.copy_swap
#print axioms TwoLinkRP.copy_eq
#print axioms TwoLinkRP.dep0
#print axioms TwoLinkRP.dep1
#print axioms TwoLinkRP.two_rp
#print axioms TwoLinkRP.gram_rp
