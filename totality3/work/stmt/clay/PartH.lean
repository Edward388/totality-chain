/-
  stmt/clay/PartH — T45C-c5 toolkit: the partial Haar integral partH (integrate the first matrix, keep the second)
  at rational points of the second matrix.
    specH         specialise the variables outside the first matrix to rational values
    ev_partH      evP ρ (partH h F) = h (specH ρ F)                  (h = haarSU2, linear)
    ev_specH      evP σ (specH ρ F) = evP (σ on the first matrix, ρ elsewhere) F
    partH_peq     PEq F G → PEq (partH F) (partH G)                  (via MPIdent.haar_congr)
    InId_partH    an ideal of the second matrix is stable under partH
  Lean 4 core only, no axioms.
-/
import stmt.clay.IdAlg
import stmt.clay.HaarLin
import stmt.clay.MPIdent

namespace Open.YangMillsC.PartH

open LibRat Open.YangMills Open.YangMillsC LibRing Open.YangMillsC.Lem Open.YangMillsC.IdAlg

/-- the first-matrix part and the rest of a monomial -/
def fX (N : Nat) (m : List Nat) : List Nat := m.filter (isX N)
def fN (N : Nat) (m : List Nat) : List Nat := m.filter (fun v => !isX N v)

def specH (N : Nat) (ρ : Nat → Q) : MP → MP
  | [] => []
  | (c, m) :: r => (mulQ c (evMono ρ (fN N m)), fX N m) :: specH N ρ r

/-- σ on the first matrix, ρ elsewhere -/
def mix (N : Nat) (σ ρ : Nat → Q) (v : Nat) : Q := cond (isX N v) (σ v) (ρ v)

theorem ev_split (N : Nat) (τ : Nat → Q) : ∀ m : List Nat,
    evMono τ m = mulQ (evMono τ (fX N m)) (evMono τ (fN N m))
  | [] => by show ratR.one = ratR.mul ratR.one ratR.one; lib_ring
  | a :: m => by
    have ih : evMono τ m = ratR.mul (evMono τ (m.filter (isX N))) (evMono τ (m.filter (fun v => !isX N v))) :=
      ev_split N τ m
    unfold fX fN
    cases h : isX N a with
    | true =>
      simp only [List.filter, h, Bool.not_true]
      show ratR.mul (τ a) (evMono τ m) = ratR.mul (ratR.mul (τ a) (evMono τ (m.filter (isX N)))) (evMono τ (m.filter (fun v => !isX N v)))
      rw [ih]; lib_ring
    | false =>
      simp only [List.filter, h, Bool.not_false]
      show ratR.mul (τ a) (evMono τ m) = ratR.mul (evMono τ (m.filter (isX N))) (ratR.mul (τ a) (evMono τ (m.filter (fun v => !isX N v))))
      rw [ih]; lib_ring

theorem ev_fX (N : Nat) (σ ρ : Nat → Q) : ∀ m : List Nat, evMono (mix N σ ρ) (fX N m) = evMono σ (fX N m)
  | [] => rfl
  | a :: m => by
    have ih := ev_fX N σ ρ m
    unfold fX at ih ⊢
    cases h : isX N a with
    | true =>
      simp only [List.filter, h]
      show mulQ (mix N σ ρ a) _ = mulQ (σ a) _
      rw [ih]; unfold mix; rw [h] <;> rfl
    | false =>
      simp only [List.filter, h]
      exact ih

theorem ev_fN (N : Nat) (σ ρ : Nat → Q) : ∀ m : List Nat, evMono (mix N σ ρ) (fN N m) = evMono ρ (fN N m)
  | [] => rfl
  | a :: m => by
    have ih := ev_fN N σ ρ m
    unfold fN at ih ⊢
    cases h : isX N a with
    | true =>
      simp only [List.filter, h, Bool.not_true]
      exact ih
    | false =>
      simp only [List.filter, h, Bool.not_false]
      show mulQ (mix N σ ρ a) _ = mulQ (ρ a) _
      rw [ih]; unfold mix; rw [h] <;> rfl

theorem ev_specH (N : Nat) (σ ρ : Nat → Q) : ∀ F : MP, evP σ (specH N ρ F) = evP (mix N σ ρ) F
  | [] => rfl
  | (c, m) :: r => by
    show ratR.add (ratR.mul (ratR.mul c (evMono ρ (fN N m))) (evMono σ (fX N m))) (evP σ (specH N ρ r)) =
      ratR.add (ratR.mul c (evMono (mix N σ ρ) m)) (evP (mix N σ ρ) r)
    rw [ev_specH N σ ρ r, ev_split N (mix N σ ρ) m, ev_fX, ev_fN]
    show ratR.add (ratR.mul (ratR.mul c (evMono ρ (fN N m))) (evMono σ (fX N m))) _ =
      ratR.add (ratR.mul c (ratR.mul (evMono σ (fX N m)) (evMono ρ (fN N m)))) _
    lib_ring

theorem fX_only (N : Nat) : ∀ m : List Nat, ∀ v, v ∈ fX N m → isX N v = true
  | [], _, hv => nomatch hv
  | a :: m, v, hv => by
    unfold fX at hv
    cases h : isX N a with
    | true =>
      simp only [List.filter, h] at hv
      cases hv with
      | head => exact h
      | tail _ hv' => exact fX_only N m v hv'
    | false =>
      simp only [List.filter, h] at hv
      exact fX_only N m v hv

theorem specH_only (N : Nat) (ρ : Nat → Q) : ∀ F : MP, OnlyX N (specH N ρ F)
  | [] => fun _ ht => nomatch ht
  | (c, m) :: r => fun t ht v hv => by
    cases ht with
    | head => exact fX_only N m v hv
    | tail _ ht' => exact specH_only N ρ r t ht' v hv

/-! ## evaluation of the partial integral -/

theorem haar_mono (c : Q) (m : List Nat) : haarSU2 [(c, m)] = mulQ c (haarSU2 [(oneQ, m)]) := by
  show momP (mpAdd (mpScale c [] (substMono quatSub m)) []) = mulQ c (momP (mpAdd (mpScale oneQ [] (substMono quatSub m)) []))
  unfold mpAdd
  rw [HaarLin.momP_app, HaarLin.momP_app, HaarLin.momP_scale, HaarLin.momP_scale]
  show ratR.add (ratR.mul c (momP (substMono quatSub m))) ratR.zero =
    ratR.mul c (ratR.add (ratR.mul ratR.one (momP (substMono quatSub m))) ratR.zero)
  lib_ring

theorem haar_cons (t : Q × List Nat) (r : MP) : haarSU2 (t :: r) = addQ (haarSU2 [t]) (haarSU2 r) :=
  HaarLin.haar_add [t] r

/-- **the partial integral at a rational point of the second matrix** -/
theorem ev_partH (ρ : Nat → Q) : ∀ F : MP, evP ρ (partH SU2.N haarSU2 F) = haarSU2 (specH SU2.N ρ F)
  | [] => rfl
  | (c, m) :: r => by
    show evP ρ (mpAdd (partMono SU2.N haarSU2 c m) (partH SU2.N haarSU2 r)) = haarSU2 ((mulQ c (evMono ρ (fN SU2.N m)), fX SU2.N m) :: specH SU2.N ρ r)
    rw [evP_add, ev_partH ρ r, haar_cons, haar_mono]
    show ratR.add (ratR.add (ratR.mul (ratR.mul c (haarSU2 [(oneQ, fX SU2.N m)])) (evMono ρ (fN SU2.N m))) ratR.zero) _ =
      ratR.add (ratR.mul (ratR.mul c (evMono ρ (fN SU2.N m))) (haarSU2 [(oneQ, fX SU2.N m)])) _
    lib_ring

/-- **partH respects polynomial identity** -/
theorem partH_peq (F G : MP) (h : PEq F G) : PEq (partH SU2.N haarSU2 F) (partH SU2.N haarSU2 G) := fun ρ => by
  rw [ev_partH, ev_partH]
  exact MPIdent.haar_congr _ _ (specH_only _ ρ F) (specH_only _ ρ G)
    (fun σ => by rw [ev_specH, ev_specH]; exact h _)

theorem peq_trans {p q r : MP} (a : PEq p q) (b : PEq q r) : PEq p r := fun ρ => (a ρ).trans (b ρ)
theorem peq_symm {p q : MP} (a : PEq p q) : PEq q p := fun ρ => (a ρ).symm

theorem mul_comm_peq (p q : MP) : PEq (mpMul p q) (mpMul q p) := fun ρ => by
  rw [evP_mul, evP_mul]; show ratR.mul (evP ρ p) (evP ρ q) = ratR.mul (evP ρ q) (evP ρ p); lib_ring

/-- generators free of the first matrix -/
def GensNoX (gens : List MP) : Prop := ∀ g, g ∈ gens → ∀ t, t ∈ g → NoX SU2.N t.2

/-- **an ideal of the second matrix is stable under the partial integral** -/
theorem InId_partH (gens : List MP) (hg : GensNoX gens) : ∀ F, InId gens F → InId gens (partH SU2.N haarSU2 F) := by
  intro F h
  induction h with
  | zero => exact InId.zero
  | gen g q hmem =>
    have a := partH_peq _ _ (mul_comm_peq q g)
    have b := partH_mul SU2.N haarSU2 q g (hg g hmem)
    exact InId.congr _ _ (peq_symm (peq_trans a b)) (InId.congr _ _ (mul_comm_peq _ _) (InId.gen g _ hmem))
  | add p q _ _ ih1 ih2 => rw [partH_app]; exact InId.add _ _ ih1 ih2
  | congr p q he _ ih => exact InId.congr _ _ (partH_peq _ _ he) ih

/-- partH of a difference -/
theorem partH_sub (F G : MP) :
    PEq (partH SU2.N haarSU2 (mpSub F G)) (mpSub (partH SU2.N haarSU2 F) (partH SU2.N haarSU2 G)) := fun ρ => by
  show evP ρ (partH SU2.N haarSU2 (mpAdd F (mpScale (negQ oneQ) [] G))) = evP ρ (mpAdd (partH SU2.N haarSU2 F) (mpScale (negQ oneQ) [] (partH SU2.N haarSU2 G)))
  rw [partH_app, evP_add, evP_add, partH_scale SU2.N haarSU2 (negQ oneQ) [] (fun _ h => nomatch h) G ρ]

end Open.YangMillsC.PartH

#print axioms Open.YangMillsC.PartH.ev_split
#print axioms Open.YangMillsC.PartH.ev_fX
#print axioms Open.YangMillsC.PartH.ev_fN
#print axioms Open.YangMillsC.PartH.ev_specH
#print axioms Open.YangMillsC.PartH.fX_only
#print axioms Open.YangMillsC.PartH.specH_only
#print axioms Open.YangMillsC.PartH.haar_mono
#print axioms Open.YangMillsC.PartH.haar_cons
#print axioms Open.YangMillsC.PartH.ev_partH
#print axioms Open.YangMillsC.PartH.partH_peq
#print axioms Open.YangMillsC.PartH.peq_trans
#print axioms Open.YangMillsC.PartH.peq_symm
#print axioms Open.YangMillsC.PartH.mul_comm_peq
#print axioms Open.YangMillsC.PartH.InId_partH
#print axioms Open.YangMillsC.PartH.partH_sub
