/-
  ym/CrossPlaq — T45C-g7c step 5: in axial gauge (the links crossing the reflection plane set to 1) the crossing
  plaquette of the lower link b and its mirror n − (b+1) is Re tr(X_b X_{n−(b+1)}^*), and this is the linear Gram
  form Σ_v x_v θx_v over the 2N² coordinates of the block b.  Hence every product over crossing links of truncated
  exponentials Σ_{k<K} c_k (Re tr X_b X_{b'}^*)^k with c_k ≥ 0 is a Gram weight, and
    rp_cross   ∫ F · θF · Π_{b ∈ bs} Σ_k c_k (Re tr X_b θX_b^*)^k ≥ 0   for F in the lower half, all b < k
  for every Haar integral h of a gauge group (polynomial model, n = k + k links).
    cross_eq   the value of the linear Gram form of block b is rtr (X_b X_{n−(b+1)}^*)        (TraceRP.dot_rtr)
    crossV     the value of the full crossing weight
  Lean 4 core only, no axioms.
-/
import ym.GramPoly
import ym.MatEval

namespace CrossPlaq

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP HaarGenI HaarGenS PlaqAlg YMChain
  GramPoly

/-! ## coordinates of a block -/

/-- the variable of the coordinate (i, j, im?) of the matrix starting at o -/
def cIdx (N o : Nat) (a : Nat × Nat × Bool) : Nat := o + (2 * (a.1 * N + a.2.1) + cond a.2.2 1 0)

def blockV (N o : Nat) : List Nat := (TraceRP.coordL N).map (cIdx N o)

theorem mul_le_l (k : Nat) {a b : Nat} (h : a ≤ b) : k * a ≤ k * b := by
  obtain ⟨d, rfl⟩ := LibNatSub.le_ex h
  have e : k * (a + d) = k * a + k * d := by lib_nat
  rw [e]; exact Nat.le_add_right _ _

theorem code_lt (N i j : Nat) (e : Bool) (hi : i < N) (hj : j < N) : 2 * (i * N + j) + cond e 1 0 < 2 * N * N := by
  have h1 : i * N + j + 1 ≤ N * N := by
    have h2 : i * N + (j + 1) ≤ i * N + N := Nat.add_le_add_left hj _
    rw [← succ_mul'] at h2
    exact Nat.le_trans h2 (RevBlock.mul_le_r N hi)
  have h3 : cond e 1 0 + 1 ≤ 2 := by
    cases e with
    | false => exact Nat.le_succ 1
    | true => exact Nat.le_refl 2
  have h4 : 2 * (i * N + j) + (cond e 1 0 + 1) ≤ 2 * (i * N + j) + 2 := Nat.add_le_add_left h3 _
  have h5 : 2 * (i * N + j) + 2 = 2 * (i * N + j + 1) := by lib_nat
  have h6 : 2 * (N * N) = 2 * N * N := by lib_nat
  rw [h5] at h4
  rw [← h6]
  exact Nat.le_trans h4 (mul_le_l 2 h1)

theorem mem_coord (N : Nat) (a : Nat × Nat × Bool) (h : a ∈ TraceRP.coordL N) : a.1 < N ∧ a.2.1 < N := by
  obtain ⟨p, hp, ha⟩ := SMatLook.mem_fm_inv (fun p : Nat × Nat => [(p.1, p.2, false), (p.1, p.2, true)]) (Open.YangMillsC.pairs N) h
  have hpl := SMatLook.mem_pairs_lt N p hp
  cases ha with
  | head => exact hpl
  | tail _ h' =>
    cases h' with
    | head => exact hpl
    | tail _ h'' => nomatch h''

theorem coordV_var (ρ : Nat → Q) (N o : Nat) (a : Nat × Nat × Bool) :
    TraceRP.coordV (evCM ρ (cmVar N o)) a = ρ (cIdx N o a) := by
  obtain ⟨i, j, e⟩ := a
  cases e with
  | false =>
    show (evCM ρ (cmVar N o) i j).1 = ρ (o + (2 * (i * N + j) + 0))
    rw [MatEval.ev_cmVar]
    all_goals rfl
  | true =>
    show (evCM ρ (cmVar N o) i j).2 = ρ (o + (2 * (i * N + j) + 1))
    rw [MatEval.ev_cmVar]
    all_goals rfl

theorem sumK_mem (f g : Nat × Nat × Bool → Q) : ∀ l : List (Nat × Nat × Bool), (∀ a, a ∈ l → f a = g a) →
    sumK ratR f l = sumK ratR g l
  | [], _ => rfl
  | a :: l, h => by
    show ratR.add (f a) (sumK ratR f l) = ratR.add (g a) (sumK ratR g l)
    rw [h a (List.Mem.head _), sumK_mem f g l (fun b hb => h b (List.Mem.tail _ hb))]

theorem grV_lin (B n : Nat) (ρ : Nat → Q) : ∀ V : List Nat,
    grV B n ρ (linL V) = sumK ratR (fun v => ratR.mul (ρ v) (ρ (RevBlock.rv B n v))) V
  | [] => rfl
  | v :: V => by
    show ratR.add (ratR.mul oneQ (ratR.mul (evP ρ (mpV v)) (evP (fun w => ρ (RevBlock.rv B n w)) (mpV v)))) (grV B n ρ (linL V)) =
      ratR.add (ratR.mul (ρ v) (ρ (RevBlock.rv B n v))) _
    rw [evP_V, evP_V, grV_lin B n ρ V]
    show ratR.add (ratR.mul ratR.one _) _ = _
    generalize ratR.mul (ρ v) (ρ (RevBlock.rv (B) n v)) = u
    lib_ring

/-- **the linear Gram form of block b is the crossing plaquette Re tr (X_b X_{n−(b+1)}^*)** -/
theorem cross_eq (N n b : Nat) (hb : b < n) (ρ : Nat → Q) :
    grV (2 * N * N) n ρ (linL (blockV N (b * (2 * N * N)))) =
      rtr N (qMul N (evCM ρ (cmVar N (b * (2 * N * N)))) (qStar (evCM ρ (cmVar N ((n - (b + 1)) * (2 * N * N)))))) := by
  rw [← TraceRP.dot_rtr, grV_lin, blockV, TraceRP.sumK_map]
  refine sumK_mem _ _ (TraceRP.coordL N) (fun a ha => ?_)
  show ratR.mul (ρ (cIdx N (b * (2 * N * N)) a)) (ρ (RevBlock.rv (2 * N * N) n (cIdx N (b * (2 * N * N)) a))) =
    ratR.mul (TraceRP.coordV (evCM ρ (cmVar N (b * (2 * N * N)))) a)
      (TraceRP.coordV (evCM ρ (cmVar N ((n - (b + 1)) * (2 * N * N)))) a)
  rw [coordV_var, coordV_var]
  have hl := mem_coord N a ha
  have e : RevBlock.rv (2 * N * N) n (cIdx N (b * (2 * N * N)) a) = cIdx N ((n - (b + 1)) * (2 * N * N)) a :=
    RevBlock.rvA_in _ n 0 b _ hb (code_lt N a.1 a.2.1 a.2.2 hl.1 hl.2)
  rw [e]

/-! ## the crossing weight -/

/-- the truncated exponential of the crossing plaquette of b, coefficients cs -/
def crossE (N n b : Nat) (cs : List Q) : List (Q × MP) := expL (linL (blockV N (b * (2 * N * N)))) 0 cs

/-- the product over the crossing links bs -/
def crossW (N n : Nat) (cs : List Q) : List Nat → List (Q × MP)
  | [] => powL [] 0
  | b :: bs => prodL (crossE N n b cs) (crossW N n cs bs)

theorem blockV_lt (N b k : Nat) (hb : b < k) : ∀ v, v ∈ blockV N (b * (2 * N * N)) → v < k * (2 * N * N) := fun v hv => by
  obtain ⟨a, ha, rfl⟩ := SMatLook.mem_mp_inv (cIdx N (b * (2 * N * N))) (TraceRP.coordL N) hv
  have hl := mem_coord N a ha
  have h1 : b * (2 * N * N) + (2 * (a.1 * N + a.2.1) + cond a.2.2 1 0) < (b + 1) * (2 * N * N) := by
    rw [show (b + 1) * (2 * N * N) = b * (2 * N * N) + 2 * N * N from Nat.succ_mul b (2 * N * N)]; exact RevBlock.lt_add_r _ (code_lt N a.1 a.2.1 a.2.2 hl.1 hl.2)
  exact Nat.lt_of_lt_of_le h1 (RevBlock.mul_le_r _ hb)

theorem good_cross (N n k : Nat) (cs : List Q) (hcs : ∀ c, c ∈ cs → NN c) :
    ∀ bs : List Nat, (∀ b, b ∈ bs → b < k) → GoodL (k * (2 * N * N)) (crossW N n cs bs)
  | [], _ => good_pow [] (fun _ hp => nomatch hp) 0
  | b :: bs, hbs => good_prod
      (good_exp _ (good_lin _ _ (blockV_lt N b k (hbs b (List.Mem.head _)))) 0 cs hcs)
      (good_cross N n k cs hcs bs (fun c hc => hbs c (List.Mem.tail _ hc)))

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **reflection positivity of the truncated Wilson crossing weight in axial gauge, every gauge group** -/
theorem rp_cross (k : Nat) (F : MP) (hF : MPIdent.VarsLt (k * (2 * G.N * G.N)) F) (cs : List Q)
    (hcs : ∀ c, c ∈ cs → NN c) (bs : List Nat) (hbs : ∀ b, b ∈ bs → b < k) :
    NN (integN G h (k + k) (mpMul (mpMul F (RevBlock.revP (2 * G.N * G.N) (k + k) F))
      (grP (2 * G.N * G.N) (k + k) (crossW G.N (k + k) cs bs)))) :=
  rp_gram G h hh k F hF _ (good_cross G.N (k + k) k cs hcs bs hbs)

end

end CrossPlaq

#print axioms CrossPlaq.code_lt
#print axioms CrossPlaq.coordV_var
#print axioms CrossPlaq.grV_lin
#print axioms CrossPlaq.cross_eq
#print axioms CrossPlaq.blockV_lt
#print axioms CrossPlaq.good_cross
#print axioms CrossPlaq.rp_cross
