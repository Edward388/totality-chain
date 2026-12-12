/-
  lib/SplitExact.lean — T46 shared library: the split short exact sequence 0 → R^a → R^(a+b) → R^b → 0
  of finite free modules (ModFin), any commutative ring.
    incl i j = δ_ij          ι : R^a → R^(a+b)        (rows a + b, columns a)
    proj i k = δ_(a+i),k     π : R^(a+b) → R^b        (rows b, columns a + b)
    ident_ne                 i ≠ j ⇒ δ_ij = 0
    incl_apply, incl_high    (ι x)_i = x_i for i < a, = 0 for a ≤ i
    proj_apply               (π y)_i = y_(a+i)
    incl_inj                 ker ι = 0                 (exact at R^a)
    exact_mid                ker π = im ι              (exact at R^(a+b), ModFin.Exact)
    proj_surj                im π = R^b                (exact at R^b), with the section σ z = Σ_j δ_(k,a+j) z_j
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.KronVec

namespace LibSplitExact
open DetChain LibSemi LibSum LibLegSum LibMat LibModFin LibKronVec

variable {R : Type} (K : CRing R)

def incl : Nat → Nat → R := fun i j => ident (toSemi K) i j
def proj (a : Nat) : Nat → Nat → R := fun i k => ident (toSemi K) (a + i) k

theorem ident_ne {i j : Nat} (h : i ≠ j) : ident (toSemi K) i j = K.zero := by
  show indK (toSemi K) (decide (i = j)) = K.zero
  rw [decide_eq_false h]; rfl

theorem add_cancel_l : ∀ (a : Nat) {i j : Nat}, a + i = a + j → i = j
  | 0, i, j, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | a + 1, i, j, h => by
    have h' : (a + i) + 1 = (a + j) + 1 := by rw [Nat.add_right_comm, h, Nat.add_right_comm]
    exact add_cancel_l a (Nat.succ.inj h')

theorem incl_apply (a : Nat) (x : Nat → R) (i : Nat) (hi : i < a) : mvec (toSemi K) a (incl K) x i = x i :=
  pick K a x i hi

theorem incl_high (a : Nat) (x : Nat → R) (i : Nat) (hi : a ≤ i) : mvec (toSemi K) a (incl K) x i = K.zero := by
  show sum (toSemi K) (fun j => K.mul (ident (toSemi K) i j) (x j)) (rng a) = K.zero
  rw [sum_ext_mem (toSemi K) _ (fun _ => K.zero) (rng a) (fun j hj => by
    have hne : i ≠ j := fun e => Nat.lt_irrefl j (Nat.lt_of_lt_of_le (LibBinom.mem_rng hj) (e ▸ hi))
    show K.mul (ident (toSemi K) i j) (x j) = K.zero
    rw [ident_ne K hne]; lib_ring)]
  exact sum_zero (toSemi K) _

theorem proj_apply (a b : Nat) (y : Nat → R) (i : Nat) (hi : i < b) : mvec (toSemi K) (a + b) (proj K a) y i = y (a + i) :=
  pick K (a + b) y (a + i) (Nat.add_lt_add_left hi a)

/-- **Exact at R^a**: ι is injective. -/
theorem incl_inj (a b : Nat) (x : Nat → R) (h : Ker K (a + b) a (incl K) x) : VEq a x (vzero K) := fun i hi => by
  have t := h i (Nat.lt_of_lt_of_le hi (Nat.le_add_right a b))
  rw [incl_apply K a x i hi] at t
  exact t

/-- **Exact at R^(a+b)**: ker π = im ι. -/
theorem exact_mid (a b : Nat) : Exact K b (a + b) a (proj K a) (incl K) := fun y => by
  refine ⟨fun hy => ⟨y, fun i hi => ?_⟩, fun ⟨x, hx⟩ i hi => ?_⟩
  · cases Nat.lt_or_ge i a with
    | inl hl => exact incl_apply K a y i hl
    | inr hg =>
      rw [incl_high K a y i hg]
      obtain ⟨k, hk⟩ := Nat.le.dest hg
      have hkb : k < b := by
        have : a + k < a + b := by rw [hk]; exact hi
        exact Nat.lt_of_add_lt_add_left this
      have t := hy k hkb
      rw [proj_apply K a b y k hkb, hk] at t
      exact t.symm
  · rw [← mvec_congr K (a + b) (proj K a) _ _ hx i, proj_apply K a b _ i hi]
    exact incl_high K a x (a + i) (Nat.le_add_right a i)

/-- The section σ : R^b → R^(a+b). -/
def sec (a b : Nat) (z : Nat → R) : Nat → R := fun k => sum (toSemi K) (fun j => K.mul (ident (toSemi K) k (a + j)) (z j)) (rng b)

/-- **Exact at R^b**: π is surjective (π σ = id). -/
theorem proj_surj (a b : Nat) (z : Nat → R) : Img K b (a + b) (proj K a) z := ⟨sec K a b z, fun i hi => by
  rw [proj_apply K a b _ i hi]
  show sum (toSemi K) (fun j => K.mul (ident (toSemi K) (a + i) (a + j)) (z j)) (rng b) = z i
  rw [sum_ext (toSemi K) _ (fun j => K.mul (ident (toSemi K) i j) (z j)) (fun j => by
    show K.mul (indK (toSemi K) (decide (a + i = a + j))) (z j) = K.mul (indK (toSemi K) (decide (i = j))) (z j)
    rw [LibGS.decide_congr (p := a + i = a + j) (q := i = j) (add_cancel_l a) (fun e => by rw [e])])]
  exact pick K b z i hi⟩

end LibSplitExact

#print axioms LibSplitExact.ident_ne
#print axioms LibSplitExact.add_cancel_l
#print axioms LibSplitExact.incl_apply
#print axioms LibSplitExact.incl_high
#print axioms LibSplitExact.proj_apply
#print axioms LibSplitExact.incl_inj
#print axioms LibSplitExact.exact_mid
#print axioms LibSplitExact.proj_surj
