/-
  ym/HaarGenJ — T45C-g1 step 20 (polynomial model, part 4): the product Haar integral of a gauge group kills the ideal
  of the group equations on the links of the box.  For an equation f of G in the coordinates of one matrix (f ∈ G.all,
  OnlyX), its copy on the link b is shiftB b f (variables moved up by b·2N²), and ∫_{n links} (shiftB b f) · q = 0 for
  every polynomial q when b < n (HaarOK.supp at the link b, reached by peeling the links before it).
    evC_shiftB_cons   the copy on link b+1 at (σ :: c) is the copy on link b at c
    evC_shiftB0       the copy on link 0 at (σ :: c) is f at σ
    partC_gen0        the first-link integral of (shiftB 0 f) · q vanishes at every configuration
    integN_gen        ∫_{n links} (shiftB b f) · q = 0 for b < n
    integN_ideal      the same for finite sums of such products (IdealE)
  Lean 4 core only, no axioms.
-/
import ym.HaarGenS

namespace HaarGenJ

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.PartH HaarGenP HaarGenI
  HaarGenS Open.YangMillsC.RatORing

/-- move every variable up by k -/
def shiftUp (k : Nat) (F : MP) : MP := F.map (fun t => (t.1, t.2.map (fun v => v + k)))

theorem evMono_up (ρ : Nat → Q) (k : Nat) : ∀ m : List Nat, evMono ρ (m.map (fun v => v + k)) = evMono (fun v => ρ (v + k)) m
  | [] => rfl
  | v :: m => congrArg (mulQ (ρ (v + k))) (evMono_up ρ k m)

theorem evP_up (ρ : Nat → Q) (k : Nat) : ∀ F : MP, evP ρ (shiftUp k F) = evP (fun v => ρ (v + k)) F
  | [] => rfl
  | (c, m) :: r => by
    show addQ (mulQ c (evMono ρ (m.map (fun v => v + k)))) (evP ρ (shiftUp k r)) = _
    rw [evMono_up, evP_up ρ k r]
    rfl

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

/-- the copy of f on the link b -/
def shiftB (b : Nat) (f : MP) : MP := shiftUp (b * (2 * G.N * G.N)) f

theorem blt_big (x B : Nat) : Nat.blt (x + B) B = false := by
  show Nat.ble (x + B + 1) B = false
  rw [show x + B + 1 = (x + 1) + B from by rw [Nat.add_assoc, Nat.add_comm B 1, ← Nat.add_assoc],
    show Nat.ble ((x + 1) + B) B = Nat.ble ((x + 1) + B) (0 + B) from by rw [Nat.zero_add]]
  exact ble_add_r (x + 1) 0 B

theorem val_up (σ : Nat → Q) (c : List (Nat → Q)) (b v : Nat) :
    valOf (2 * G.N * G.N) (σ :: c) (v + (b + 1) * (2 * G.N * G.N)) = valOf (2 * G.N * G.N) c (v + b * (2 * G.N * G.N)) := by
  rw [succ_mul' b (2 * G.N * G.N), ← Nat.add_assoc]
  show cond (Nat.blt (v + b * (2 * G.N * G.N) + 2 * G.N * G.N) (2 * G.N * G.N)) _ _ = _
  rw [blt_big]
  show valOf (2 * G.N * G.N) c (v + b * (2 * G.N * G.N) + 2 * G.N * G.N - 2 * G.N * G.N) = _
  rw [LibNatSub.add_sub_r]

theorem evC_shiftB_cons (b : Nat) (f : MP) (σ : Nat → Q) (c : List (Nat → Q)) :
    evC G.N (shiftB G (b + 1) f) (σ :: c) = evC G.N (shiftB G b f) c := by
  show evP _ (shiftUp _ f) = evP _ (shiftUp _ f)
  rw [evP_up, evP_up]
  exact evP_ext (fun v => val_up G σ c b v) f

theorem evC_shiftB0 (f : MP) (hf : OnlyX G.N f) (σ : Nat → Q) (c : List (Nat → Q)) :
    evC G.N (shiftB G 0 f) (σ :: c) = evP σ f := by
  show evP _ (shiftUp _ f) = _
  rw [evP_up]
  have e : ∀ F : MP, OnlyX G.N F → evP (fun v => valOf (2 * G.N * G.N) (σ :: c) (v + 0 * (2 * G.N * G.N))) F = evP σ F := by
    intro F
    induction F with
    | nil => intro _; rfl
    | cons t r ih =>
      intro hF
      cases t with
      | mk k m =>
        have hm : ∀ v, v ∈ m → isX G.N v = true := fun v hv => hF (k, m) (List.Mem.head _) v hv
        have em : ∀ m' : List Nat, (∀ v, v ∈ m' → isX G.N v = true) →
            evMono (fun v => valOf (2 * G.N * G.N) (σ :: c) (v + 0 * (2 * G.N * G.N))) m' = evMono σ m' := by
          intro m'
          induction m' with
          | nil => intro _; rfl
          | cons v m' ihm =>
            intro hv
            show mulQ (valOf (2 * G.N * G.N) (σ :: c) (v + 0 * (2 * G.N * G.N))) _ = mulQ (σ v) _
            rw [ihm (fun w hw => hv w (List.Mem.tail _ hw)), Nat.zero_mul]
            show mulQ (cond (Nat.blt (v + 0) (2 * G.N * G.N)) (σ (v + 0)) _) _ = _
            have hx : Nat.blt v (2 * G.N * G.N) = true := hv v (List.Mem.head _)
            show mulQ (cond (Nat.blt v (2 * G.N * G.N)) (σ v) _) _ = _
            rw [hx]
            rfl
        show addQ (mulQ k (evMono _ m)) (evP _ r) = addQ (mulQ k (evMono σ m)) (evP σ r)
        rw [em m hm, ih (fun t ht => hF t (List.Mem.tail _ ht))]
  exact e f hf

include hh in
/-- **the first-link integral of an equation times anything vanishes** -/
theorem partC_gen0 (f : MP) (hfG : f ∈ G.all) (hf : OnlyX G.N f) (q : MP) (c : List (Nat → Q)) :
    evC G.N (partC G h (mpMul (shiftB G 0 f) q)) c = zeroQ := by
  rw [ev_partC G h hh]
  rw [hh.congr _ (mpMul (specH G.N (restV G c) q) f) (specH_only _ _ _)
    (onlyX_mul G.N _ _ (specH_only _ _ q) hf) (fun σ => by
      rw [spec_ev, evC_mul, evP_mul, spec_ev, evC_shiftB0 G f hf]
      exact ratR.mul_comm _ _)]
  exact hh.supp f _ hfG (specH_only _ _ q)

include hh in
/-- **∫ (copy of an equation on a link of the box) · q = 0** -/
theorem integN_gen (f : MP) (hfG : f ∈ G.all) (hf : OnlyX G.N f) : ∀ (n b : Nat) (q : MP), b < n →
    integN G h n (mpMul (shiftB G b f) q) = zeroQ
  | 0, _, _, hb => absurd hb (Nat.not_lt_zero _)
  | n + 1, 0, q, _ => by
    rw [integN_succ]
    show integN G h n (partC G h (mpMul (shiftB G 0 f) q)) = zeroQ
    rw [integN_ext G h hh n (partC G h (mpMul (shiftB G 0 f) q)) [] (fun c _ => partC_gen0 G h hh f hfG hf q c)]
    rfl
  | n + 1, b + 1, q, hb => by
    rw [integN_succ]
    show integN G h n (partC G h (mpMul (shiftB G (b + 1) f) q)) = zeroQ
    rw [integN_ext G h hh n (partC G h (mpMul (shiftB G (b + 1) f) q)) (mpMul (shiftB G b f) (partC G h q)) (fun c _ => by
      rw [partC_mulc G h hh _ q c _ (fun σ => evC_shiftB_cons G b f σ c), evC_mul])]
    exact integN_gen f hfG hf n b _ (Nat.lt_of_succ_lt_succ hb)

/-- the polynomial Σ_i (copy of f_i on link b_i) · q_i -/
def idealP : List (Nat × MP × MP) → MP
  | [] => []
  | g :: gs => mpAdd (mpMul (shiftB G g.1 g.2.1) g.2.2) (idealP gs)

/-- J is (semantically) in the ideal of the equations on the n links of the box -/
def IdealE (n : Nat) (J : MP) : Prop :=
  ∃ gs : List (Nat × MP × MP), (∀ g, g ∈ gs → g.1 < n ∧ g.2.1 ∈ G.all ∧ OnlyX G.N g.2.1) ∧
    ∀ c : List (Nat → Q), evC G.N J c = evC G.N (idealP G gs) c

include hh in
theorem integN_idealP (n : Nat) : ∀ gs : List (Nat × MP × MP), (∀ g, g ∈ gs → g.1 < n ∧ g.2.1 ∈ G.all ∧ OnlyX G.N g.2.1) →
    integN G h n (idealP G gs) = zeroQ
  | [], _ => rfl
  | g :: gs, hg => by
    show integN G h n (mpAdd _ _) = _
    rw [integN_app, integN_idealP n gs (fun g' h' => hg g' (List.Mem.tail _ h'))]
    have hg0 := hg g (List.Mem.head _)
    rw [integN_gen G h hh g.2.1 hg0.2.1 hg0.2.2 n g.1 g.2.2 hg0.1]
    show ratR.add ratR.zero ratR.zero = ratR.zero
    lib_ring

include hh in
/-- **the product Haar integral kills the ideal of the box** -/
theorem integN_ideal (n : Nat) (J : MP) (hJ : IdealE G n J) : integN G h n J = zeroQ := by
  obtain ⟨gs, hg, he⟩ := hJ
  rw [integN_ext G h hh n J (idealP G gs) (fun c _ => he c)]
  exact integN_idealP G h hh n gs hg

end

end HaarGenJ

#print axioms HaarGenJ.evC_shiftB_cons
#print axioms HaarGenJ.evC_shiftB0
#print axioms HaarGenJ.partC_gen0
#print axioms HaarGenJ.integN_gen
#print axioms HaarGenJ.integN_ideal
