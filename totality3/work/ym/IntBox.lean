/-
  ym/IntBox — T45C-CL1-G-e, second step of IrrSearch: the integer combinations of norm one are in an explicit finite
  list.  Integer coefficients z_k with z_k² ≤ B and B ≤ b² satisfy |z_k| ≤ b, and the vectors with entries in −b … b
  are listed by box b L.  With ym/IrrBound.irr_box: if the characters χ_i have dual polynomials θ_k with
  h(θ_k θ_k) ≤ B ≤ b², then every integer combination f = Σ z_i χ_i with h(f f) = 1 has its coefficient vector in
  box b L, so the norm-one vectors are found by checking finitely many candidates (ℚ has decidable equality).
    zQ, zQ_sq        integers in ℚ, z² = |z|²
    abs_le_of_sq     z² ≤ B ≤ b² ⇒ |z| ≤ b
    rng, mem_rng     the integers −b … b
    vec, box, mem_box   the vectors of length L
    irr_finite       **norm-one integer combinations lie in a fixed finite list**
  Lean 4 core only, no axioms.
-/
import ym.IrrBound
import ym.PlaqUnit
import ym.Geom

namespace IntBox

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP

/-- an integer as a rational -/
def zQ : Int → Q
  | .ofNat n => Indep.natR ratR n
  | .negSucc n => ratR.neg (Indep.natR ratR (n + 1))

theorem zQ_sq : ∀ z : Int, ratR.mul (zQ z) (zQ z) = Indep.natR ratR (absN z * absN z)
  | .ofNat n => (Geom.natR_mul ratR n n).symm
  | .negSucc n => by
    show ratR.mul (ratR.neg (Indep.natR ratR (n + 1))) (ratR.neg (Indep.natR ratR (n + 1))) =
      Indep.natR ratR ((n + 1) * (n + 1))
    rw [Geom.natR_mul ratR (n + 1) (n + 1)]
    generalize Indep.natR ratR (n + 1) = x
    lib_ring

theorem one_nn' : ratO.le ratR.zero ratR.one := nn_of_eq (by unfold sub; lib_ring) (LibOF.nn_one ratR ratPos)

theorem abs_le_of_sq (z : Int) (B b : Nat) (hB : B ≤ b * b)
    (h : ratPos.nn (ratR.add (Indep.natR ratR B) (ratR.neg (ratR.mul (zQ z) (zQ z))))) : absN z ≤ b := by
  cases Nat.lt_or_ge b (absN z) with
  | inr hg => exact hg
  | inl hl =>
    have s1 : b * b + 1 ≤ (b + 1) * (b + 1) :=
      Nat.add_le_add (Nat.mul_le_mul (Nat.le_succ b) (Nat.le_refl b)) (Nat.succ_le_succ (Nat.zero_le b))
    have s2 : B + 1 ≤ absN z * absN z :=
      Nat.le_trans (Nat.succ_le_succ hB) (Nat.le_trans s1 (Nat.mul_le_mul hl hl))
    have m : ratO.le (Indep.natR ratR (B + 1)) (Indep.natR ratR (absN z * absN z)) :=
      Geom.natR_mono ratR ratO one_nn' _ _ s2
    rw [← zQ_sq z] at m
    have m' : ratPos.nn (sub ratR (ratR.mul (zQ z) (zQ z)) (ratR.add (Indep.natR ratR B) ratR.one)) := m
    have n1 : ratPos.nn (ratR.neg ratR.one) := by
      refine nn_of_eq ?_ (ratPos.nn_add _ _ m' h)
      generalize ratR.mul (zQ z) (zQ z) = x
      generalize Indep.natR ratR B = y
      unfold sub
      lib_ring
    exact absurd (ratOF.antisymm _ (LibOF.nn_one ratR ratPos) n1) HaarGenS.one_ne

/-! ## the box -/

/-- the integers −b … b -/
def rng : Nat → List Int
  | 0 => [Int.ofNat 0]
  | b + 1 => Int.ofNat (b + 1) :: Int.negSucc b :: rng b

theorem mem_rng : ∀ (b : Nat) (z : Int), absN z ≤ b → z ∈ rng b
  | 0, .ofNat 0, _ => List.Mem.head _
  | 0, .ofNat (n + 1), h => absurd h (Nat.not_succ_le_zero n)
  | 0, .negSucc n, h => absurd h (Nat.not_succ_le_zero n)
  | b + 1, .ofNat n, h => by
    cases GChar.le_cases n (b + 1) h with
    | inl e => rw [e]; exact List.Mem.head _
    | inr hl => exact List.Mem.tail _ (List.Mem.tail _ (mem_rng b (.ofNat n) (Nat.le_of_lt_succ hl)))
  | b + 1, .negSucc n, h => by
    cases GChar.le_cases (n + 1) (b + 1) h with
    | inl e =>
      have e' : n = b := Nat.succ.inj e
      rw [e']
      exact List.Mem.tail _ (List.Mem.head _)
    | inr hl => exact List.Mem.tail _ (List.Mem.tail _ (mem_rng b (.negSucc n) (Nat.le_of_lt_succ hl)))

/-- the first L entries of z, last first -/
def vec (z : Nat → Int) : Nat → List Int
  | 0 => []
  | L + 1 => z L :: vec z L

/-- the vectors of length L with entries in −b … b -/
def box (b : Nat) : Nat → List (List Int)
  | 0 => [[]]
  | L + 1 => (rng b).flatMap (fun a => (box b L).map (fun l => a :: l))

theorem mem_box (b : Nat) (z : Nat → Int) : ∀ L : Nat, (∀ k, k < L → absN (z k) ≤ b) → vec z L ∈ box b L
  | 0, _ => List.Mem.head _
  | L + 1, h =>
    PlaqUnit.mem_fm (fun a => (box b L).map (fun l => a :: l)) (mem_rng b (z L) (h L (Nat.lt_succ_self L)))
      (PlaqUnit.mem_mp (fun l => z L :: l) (mem_box b z L (fun k hk => h k (Nat.lt_succ_of_lt hk))))

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **the norm-one integer combinations of characters with dual polynomials lie in a fixed finite list** -/
theorem irr_finite (z : Nat → Int) (χ θ : Nat → MP) (hχ : ∀ i, OnlyX G.N (χ i)) (hθ : ∀ i, OnlyX G.N (θ i)) (L : Nat)
    (hd : ∀ i k, i < L → k < L → h (mpMul (χ i) (θ k)) = cond (Nat.beq i k) ratR.one ratR.zero)
    (B b : Nat) (hB : B ≤ b * b)
    (hθB : ∀ k, k < L → ratPos.nn (ratR.add (Indep.natR ratR B) (ratR.neg (h (mpMul (θ k) (θ k))))))
    (h1 : h (mpMul (GCharP.wsum (fun i => zQ (z i)) χ L) (GCharP.wsum (fun i => zQ (z i)) χ L)) = ratR.one) :
    vec z L ∈ box b L :=
  mem_box b z L (fun k hk => by
    have c : ratPos.nn (ratR.add (h (mpMul (θ k) (θ k))) (ratR.neg (ratR.mul (zQ (z k)) (zQ (z k))))) :=
      IrrBound.irr_box G h hh (fun i => zQ (z i)) χ θ hχ hθ L hd h1 k hk
    refine abs_le_of_sq (z k) B b hB ?_
    refine nn_of_eq ?_ (ratPos.nn_add _ _ (hθB k hk) c)
    generalize h (mpMul (θ k) (θ k)) = y
    generalize Indep.natR ratR B = x
    generalize zQ (z k) = u
    lib_ring)

end

end IntBox

#print axioms IntBox.zQ_sq
#print axioms IntBox.abs_le_of_sq
#print axioms IntBox.mem_rng
#print axioms IntBox.mem_box
#print axioms IntBox.irr_finite
