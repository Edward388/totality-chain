/-
  ym/TwOnion — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 37): the sum over a cube of modes, shell by shell.
  cube F N is the triple sum over |a|, |b|, |c| ≤ N of ym/TwOrbAll, sh F N the sum over the points of the cube N + 1 which are not in the cube N.
    step     cube F (N + 1) = cube F N + sh F N
    tele     **cube F N = F(0,0,0) + Σ_{j<N} sh F j**
    mono     F ≤ G on the points of the shell gives sh F ≤ sh G; On is the predicate: all coordinates at most N + 1 in absolute value, one of them equal
    ct       **a constant g has the sum (26 + 48 N + 24 N²) g over the shell**
    ge, le   the same as bounds: 24 (N + 1)² g ≤ sh F N for g ≤ F, sh F N ≤ 26 (N + 1)² g for F ≤ g, g ≥ 0
    tot      F ≥ g_j on the shell j for j < N gives cube F N ≥ F(0,0,0) + Σ_j (26 + 48 j + 24 j²) g_j
  The values g_j for the balance of ym/TwWgt are not put in here.  Over every (ordered) commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwOrbAll

namespace TwOnion

open YMChain QBinom UVRec GaussLoss GaussSum
open SU2Char (cN)
open TwLog (Hr)
open TwOrbAll (sy cube sy_cg sy_ad sy_le Pt)

variable {R : Type} (K : DetChain.CRing R)

/-- the two ends of a side -/
def en (f : R → R) (N : Nat) : R := K.add (f (cN K (N + 1))) (f (K.neg (cN K (N + 1))))

theorem sy_s (f : R → R) (N : Nat) : sy K f (N + 1) = K.add (sy K f N) (en K f N) := by
  show K.add (f K.zero) (K.add (Hr K (fun i => K.add (f (cN K (i + 1))) (f (K.neg (cN K (i + 1))))) N) (en K f N)) =
    K.add (K.add (f K.zero) (Hr K (fun i => K.add (f (cN K (i + 1))) (f (K.neg (cN K (i + 1))))) N)) (en K f N)
  generalize Hr K (fun i => K.add (f (cN K (i + 1))) (f (K.neg (cN K (i + 1))))) N = a
  generalize en K f N = b
  lib_ring

/-- the shell -/
def sh (F : R → R → R → R) (N : Nat) : R :=
  K.add (sy K (fun a => sy K (fun b => en K (fun c => F a b c) N) N) N)
    (K.add (sy K (fun a => en K (fun b => sy K (fun c => F a b c) (N + 1)) N) N) (en K (fun a => sy K (fun b => sy K (fun c => F a b c) (N + 1)) (N + 1)) N))

theorem step (F : R → R → R → R) (N : Nat) : cube K F (N + 1) = K.add (cube K F N) (sh K F N) := by
  have h : ∀ a, sy K (fun b => sy K (fun c => F a b c) (N + 1)) (N + 1) =
      K.add (K.add (sy K (fun b => sy K (fun c => F a b c) N) N) (sy K (fun b => en K (fun c => F a b c) N) N)) (en K (fun b => sy K (fun c => F a b c) (N + 1)) N) := fun a => by
    rw [sy_s K (fun b => sy K (fun c => F a b c) (N + 1)) N, sy_cg K (fun b => sy K (fun c => F a b c) (N + 1)) (fun b => K.add (sy K (fun c => F a b c) N) (en K (fun c => F a b c) N))
      (fun b => sy_s K (fun c => F a b c) N) N, sy_ad K (fun b => sy K (fun c => F a b c) N) (fun b => en K (fun c => F a b c) N) N]
  have e : cube K F (N + 1) = K.add (sy K (fun a => sy K (fun b => sy K (fun c => F a b c) (N + 1)) (N + 1)) N) (en K (fun a => sy K (fun b => sy K (fun c => F a b c) (N + 1)) (N + 1)) N) :=
    sy_s K (fun a => sy K (fun b => sy K (fun c => F a b c) (N + 1)) (N + 1)) N
  rw [e, sy_cg K _ _ h N, sy_ad K (fun a => K.add (sy K (fun b => sy K (fun c => F a b c) N) N) (sy K (fun b => en K (fun c => F a b c) N) N))
      (fun a => en K (fun b => sy K (fun c => F a b c) (N + 1)) N) N,
    sy_ad K (fun a => sy K (fun b => sy K (fun c => F a b c) N) N) (fun a => sy K (fun b => en K (fun c => F a b c) N) N) N]
  unfold sh cube
  generalize sy K (fun a => sy K (fun b => sy K (fun c => F a b c) N) N) N = p
  generalize sy K (fun a => sy K (fun b => en K (fun c => F a b c) N) N) N = q
  generalize sy K (fun a => en K (fun b => sy K (fun c => F a b c) (N + 1)) N) N = r
  generalize en K (fun a => sy K (fun b => sy K (fun c => F a b c) (N + 1)) (N + 1)) N = s
  lib_ring

/-- **the cube shell by shell** -/
theorem tele (F : R → R → R → R) : ∀ N, cube K F N = K.add (F K.zero K.zero K.zero) (Hr K (fun j => sh K F j) N)
  | 0 => by
    show K.add (K.add (K.add (F K.zero K.zero K.zero) K.zero) K.zero) K.zero = K.add (F K.zero K.zero K.zero) K.zero
    generalize F K.zero K.zero K.zero = a
    lib_ring
  | N + 1 => by
    rw [step K F N, tele F N]
    show _ = K.add (F K.zero K.zero K.zero) (K.add (Hr K (fun j => sh K F j) N) (sh K F N))
    generalize Hr K (fun j => sh K F j) N = a
    generalize sh K F N = b
    generalize F K.zero K.zero K.zero = c
    lib_ring

/-! ## bounds -/

/-- an end point -/
def Ed (N : Nat) (a : R) : Prop := a = cN K (N + 1) ∨ a = K.neg (cN K (N + 1))
/-- a point of the shell -/
def On (N : Nat) (a b c : R) : Prop := (Pt K (N + 1) a ∧ Pt K (N + 1) b ∧ Pt K (N + 1) c) ∧ (Ed K N a ∨ Ed K N b ∨ Ed K N c)

theorem pt_up (N : Nat) (a : R) (h : Pt K N a) : Pt K (N + 1) a := by
  cases h with
  | inl h => exact Or.inl h
  | inr h =>
    obtain ⟨i, hi, h⟩ := h
    exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, h⟩

theorem pt_ed (N : Nat) (a : R) (h : Ed K N a) : Pt K (N + 1) a := Or.inr ⟨N, Nat.lt_succ_self N, h⟩

variable (O : ORing K)

theorem en_le (f g : R → R) (N : Nat) (h : ∀ a, Ed K N a → O.le (f a) (g a)) : O.le (en K f N) (en K g N) :=
  O.add_le_add _ _ _ _ (h _ (Or.inl rfl)) (h _ (Or.inr rfl))

theorem mono (F G : R → R → R → R) (N : Nat) (h : ∀ a b c, On K N a b c → O.le (F a b c) (G a b c)) : O.le (sh K F N) (sh K G N) := by
  refine O.add_le_add _ _ _ _ ?_ (O.add_le_add _ _ _ _ ?_ ?_)
  · exact sy_le K N O _ _ (fun a ha => sy_le K N O _ _ (fun b hb => en_le K O _ _ N (fun c hc =>
      h a b c ⟨⟨pt_up K N a ha, pt_up K N b hb, pt_ed K N c hc⟩, Or.inr (Or.inr hc)⟩)))
  · exact sy_le K N O _ _ (fun a ha => en_le K O _ _ N (fun b hb => sy_le K (N + 1) O _ _ (fun c hc =>
      h a b c ⟨⟨pt_up K N a ha, pt_ed K N b hb, hc⟩, Or.inr (Or.inl hb)⟩)))
  · exact en_le K O _ _ N (fun a ha => sy_le K (N + 1) O _ _ (fun b hb => sy_le K (N + 1) O _ _ (fun c hc =>
      h a b c ⟨⟨pt_ed K N a ha, hb, hc⟩, Or.inl ha⟩)))

theorem Hr_ct (g : R) : ∀ N, Hr K (fun _ => g) N = K.mul (cN K N) g
  | 0 => by
    show K.zero = K.mul K.zero g
    lib_ring
  | N + 1 => by
    show K.add (Hr K (fun _ => g) N) g = K.mul (cN K (N + 1)) g
    rw [Hr_ct g N]
    show _ = K.mul (K.add K.one (cN K N)) g
    generalize cN K N = n
    lib_ring

/-- the length of a side -/
theorem sy_ct (g : R) (N : Nat) : sy K (fun _ => g) N = K.mul (K.add K.one (K.mul (tw K) (cN K N))) g := by
  show K.add g (Hr K (fun _ => K.add g g) N) = _
  rw [Hr_ct]
  generalize cN K N = n
  unfold tw
  lib_ring

/-- the number of points of the shell -/
def cnt (N : Nat) : R := K.add (K.mul (K.mul (fo K) (K.mul (tw K) (K.add K.one (tw K)))) (K.mul (K.add (cN K N) K.one) (K.add (cN K N) K.one))) (tw K)

/-- **a constant on the shell** -/
theorem ct (g : R) (N : Nat) : sh K (fun _ _ _ => g) N = K.mul (cnt K N) g := by
  have s1 : cN K (N + 1) = K.add (cN K N) K.one := by
    show K.add K.one (cN K N) = _
    generalize cN K N = n
    lib_ring
  show K.add (sy K (fun _ => sy K (fun _ => K.add g g) N) N) (K.add (sy K (fun _ => K.add (sy K (fun _ => g) (N + 1)) (sy K (fun _ => g) (N + 1))) N)
    (K.add (sy K (fun _ => sy K (fun _ => g) (N + 1)) (N + 1)) (sy K (fun _ => sy K (fun _ => g) (N + 1)) (N + 1)))) = _
  rw [sy_ct K (K.add g g) N, sy_ct K g (N + 1), sy_ct, sy_ct, sy_ct, s1]
  unfold cnt
  generalize cN K N = n
  unfold fo tw
  lib_ring

theorem ge (h1 : O.le K.zero K.one) (F : R → R → R → R) (g : R) (g0 : O.le K.zero g) (N : Nat) (h : ∀ a b c, On K N a b c → O.le g (F a b c)) :
    O.le (K.mul (K.mul (K.mul (fo K) (K.mul (tw K) (K.add K.one (tw K)))) (K.mul (K.add (cN K N) K.one) (K.add (cN K N) K.one))) g) (sh K F N) := by
  refine O.le_trans _ _ _ ?_ (mono K O (fun _ _ _ => g) F N h)
  rw [ct]
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ (nn_add K O _ _ h1 h1) g0) ?_
  unfold cnt
  generalize K.mul (K.mul (fo K) (K.mul (tw K) (K.add K.one (tw K)))) (K.mul (K.add (cN K N) K.one) (K.add (cN K N) K.one)) = m
  unfold tw
  lib_ring

theorem le (h1 : O.le K.zero K.one) (F : R → R → R → R) (g : R) (g0 : O.le K.zero g) (N : Nat) (h : ∀ a b c, On K N a b c → O.le (F a b c) g) :
    O.le (sh K F N) (K.mul (K.mul (K.add (K.mul (fo K) (K.mul (tw K) (K.add K.one (tw K)))) (tw K)) (K.mul (K.add (cN K N) K.one) (K.add (cN K N) K.one))) g) := by
  refine O.le_trans _ _ _ (mono K O F (fun _ _ _ => g) N h) ?_
  rw [ct]
  have n0 := SU2CharExp.cN_nn K O h1 N
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (nn_add K O _ _ h1 h1) (nn_add K O _ _ (nn_add K O _ _ n0 n0) (O.mul_nonneg _ _ n0 n0))) g0) ?_
  unfold cnt
  generalize cN K N = n
  generalize K.mul (fo K) (K.mul (tw K) (K.add K.one (tw K))) = m
  unfold tw
  lib_ring

/-- **a lower bound for the cube from bounds on the shells** -/
theorem tot (F : R → R → R → R) (g : Nat → R) (N : Nat) (h : ∀ j, j < N → ∀ a b c, On K j a b c → O.le (g j) (F a b c)) :
    O.le (K.add (F K.zero K.zero K.zero) (Hr K (fun j => K.mul (cnt K j) (g j)) N)) (cube K F N) := by
  rw [tele]
  refine O.add_le_add _ _ _ _ (O.le_refl _) (TwOrbAll.Hr_le K O _ _ N N (Nat.le_refl N) (fun j hj => ?_))
  rw [← ct]
  exact mono K O _ _ j (h j hj)

end TwOnion
#print axioms TwOnion.sy_s
#print axioms TwOnion.step
#print axioms TwOnion.tele
#print axioms TwOnion.pt_up
#print axioms TwOnion.pt_ed
#print axioms TwOnion.en_le
#print axioms TwOnion.mono
#print axioms TwOnion.Hr_ct
#print axioms TwOnion.sy_ct
#print axioms TwOnion.ct
#print axioms TwOnion.ge
#print axioms TwOnion.le
#print axioms TwOnion.tot
