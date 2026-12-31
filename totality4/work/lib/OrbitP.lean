/-
  lib/OrbitP.lean — T46 shared library, cycle 615 (G368): orbit counting for a map of order p (any p; general version of agent1's Orbit5/Orbit7).

  Any commutative ring K, list els, τ : A → A, code : A → Nat injective, it τ i = τ^i:
    hypotheses  τ^{q+1} = id, (0 < d < q+1, τ^d y = y ⇒ τ y = y)  [holds if q+1 is prime],
          Σ_x f x = Σ_x f (τ x)  (sum over els is τ-invariant), H∘τ = H, τ x = x ⇒ H x = 0
    mo x       minimum of code over the orbit {τ^i x : i ≤ q}
    orbit_p    Σ_x H x = Σ_{i ≤ q} Σ_x H x·[code x = mo x]      (= (q+1)·Σ_x H x·[x is an orbit representative])
  Lean 4 core only, no axioms.
-/
import lib.DZeroRow

namespace LibOrbitP
open DetChain LibRing LibSum LibSemi LibLegSum

variable {R : Type} (K : CRing R) {A : Type}

def it (τ : A → A) : Nat → A → A
  | 0, x => x
  | i + 1, x => τ (it τ i x)

theorem it_comm (τ : A → A) : ∀ i x, it τ i (τ x) = τ (it τ i x)
  | 0, _ => rfl
  | i + 1, x => by show τ (it τ i (τ x)) = τ (τ (it τ i x)); rw [it_comm τ i x]

theorem it_add (τ : A → A) (a : Nat) : ∀ b x, it τ (a + b) x = it τ a (it τ b x)
  | 0, _ => rfl
  | b + 1, x => by show τ (it τ (a + b) x) = it τ a (τ (it τ b x)); rw [it_add τ a b x, it_comm]

def mn (a b : Nat) : Nat := cond (Nat.ble a b) a b

theorem mn_le_l (a b : Nat) : mn a b ≤ a := by
  unfold mn; cases h : Nat.ble a b
  · show b ≤ a
    cases Nat.lt_or_ge b a with
    | inl h1 => exact Nat.le_of_lt h1
    | inr h2 => rw [Nat.ble_eq_true_of_le h2] at h; exact Bool.noConfusion h
  · exact Nat.le_refl a

theorem mn_le_r (a b : Nat) : mn a b ≤ b := by
  unfold mn; cases h : Nat.ble a b
  · exact Nat.le_refl b
  · exact Nat.le_of_ble_eq_true h

theorem mn_mem (a b : Nat) : mn a b = a ∨ mn a b = b := by
  unfold mn; cases Nat.ble a b
  · exact Or.inr rfl
  · exact Or.inl rfl

def mnf : Nat → (Nat → Nat) → Nat
  | 0, f => f 0
  | k + 1, f => mn (f k) (mnf k f)

theorem mnf_le : ∀ (k : Nat) (f : Nat → Nat) (i : Nat), i < k → mnf (k) f ≤ f i
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, f, i, h => by
    show mn (f k) (mnf k f) ≤ f i
    cases Nat.lt_or_ge i k with
    | inl hi => exact Nat.le_trans (mn_le_r _ _) (mnf_le k f i hi)
    | inr hi =>
      have e : i = k := Nat.le_antisymm (Nat.le_of_lt_succ h) hi
      rw [e]; exact mn_le_l _ _

theorem mnf_att : ∀ (k : Nat) (f : Nat → Nat), ∃ i, i ≤ k ∧ mnf k f = f i
  | 0, _ => ⟨0, Nat.le_refl 0, rfl⟩
  | k + 1, f => by
    show ∃ i, i ≤ k + 1 ∧ mn (f k) (mnf k f) = f i
    cases mn_mem (f k) (mnf k f) with
    | inl h => exact ⟨k, Nat.le_succ k, h⟩
    | inr h =>
      obtain ⟨i, hi, e⟩ := mnf_att k f
      exact ⟨i, Nat.le_trans hi (Nat.le_succ k), h.trans e⟩

/-- The minimum is attained within (q+1) steps. -/
theorem mnf_att' (q : Nat) (f : Nat → Nat) : ∃ i, i < q + 1 ∧ mnf (q + 1) f = f i := by
  show ∃ i, i < q + 1 ∧ mn (f q) (mnf q f) = f i
  cases mn_mem (f q) (mnf q f) with
  | inl h => exact ⟨q, Nat.lt_succ_self q, h⟩
  | inr h =>
    obtain ⟨i, hi, e⟩ := mnf_att q f
    exact ⟨i, Nat.lt_succ_of_le hi, h.trans e⟩

theorem mnf_eq (q : Nat) (f g : Nat → Nat) (h1 : ∀ i, i < q + 1 → ∃ j, j < q + 1 ∧ f i = g j)
    (h2 : ∀ j, j < q + 1 → ∃ i, i < q + 1 ∧ g j = f i) : mnf (q + 1) f = mnf (q + 1) g := by
  obtain ⟨i0, hi0, ei⟩ := mnf_att' q f
  obtain ⟨j0, hj0, ej⟩ := mnf_att' q g
  obtain ⟨j1, hj1, e1⟩ := h1 i0 hi0
  obtain ⟨i1, hi1, e2⟩ := h2 j0 hj0
  apply Nat.le_antisymm
  · rw [ej, e2]; exact mnf_le (q + 1) f i1 hi1
  · rw [ei, e1]; exact mnf_le (q + 1) g j1 hj1

variable (τ : A → A) (code : A → Nat) (q : Nat)

def mo (x : A) : Nat := mnf (q + 1) (fun i => code (it τ i x))

theorem mo_tau (hper : ∀ x, it τ (q + 1) x = x) (x : A) : mo τ code q (τ x) = mo τ code q x := by
  unfold mo
  apply mnf_eq
  · intro i hi
    cases Nat.lt_or_ge (i + 1) (q + 1) with
    | inl h => exact ⟨i + 1, h, by show code (it τ i (τ x)) = code (τ (it τ i x)); rw [it_comm]⟩
    | inr h =>
      have e : i = q := Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_succ_le_succ h)
      refine ⟨0, Nat.succ_pos q, ?_⟩
      show code (it τ i (τ x)) = code x
      rw [it_comm, e]; exact congrArg code (hper x)
  · intro j hj
    cases j with
    | zero => exact ⟨q, Nat.lt_succ_self q, by show code x = code (it τ q (τ x)); rw [it_comm]; exact congrArg code (hper x).symm⟩
    | succ j' => exact ⟨j', Nat.lt_of_succ_lt hj, by show code (τ (it τ j' x)) = code (it τ j' (τ x)); rw [it_comm]⟩

theorem mo_it (hper : ∀ x, it τ (q + 1) x = x) (x : A) : ∀ i, mo τ code q (it τ i x) = mo τ code q x
  | 0 => rfl
  | i + 1 => (mo_tau τ code q hper (it τ i x)).trans (mo_it hper x i)

theorem uniq (hinj : ∀ u v, code u = code v → u = v) (hper : ∀ x, it τ (q + 1) x = x)
    (hprim : ∀ y d, 0 < d → d < q + 1 → it τ d y = y → τ y = y)
    (x : A) (i j : Nat) (hij : i < j) (hj : j < q + 1) (he : code (it τ i x) = code (it τ j x)) : τ x = x := by
  obtain ⟨d, hd⟩ := LibNatSub.le_ex (Nat.le_of_lt hij)
  have hy : it τ d (it τ i x) = it τ i x := by
    rw [← it_add, Nat.add_comm, ← hd]; exact (hinj _ _ he).symm
  have hd0 : 0 < d := by
    cases d with
    | zero => rw [Nat.add_zero] at hd; rw [hd] at hij; exact absurd hij (Nat.lt_irrefl _)
    | succ d' => exact Nat.succ_pos d'
  have hdq : d < q + 1 := Nat.lt_of_le_of_lt (by rw [hd]; exact Nat.le_add_left d i) hj
  have ht := hprim (it τ i x) d hd0 hdq hy
  obtain ⟨e, he'⟩ := LibNatSub.le_ex (Nat.le_of_lt (Nat.lt_trans hij hj))
  have h1 : it τ e (it τ i x) = x := by rw [← it_add, Nat.add_comm, ← he']; exact hper x
  calc τ x = τ (it τ e (it τ i x)) := by rw [h1]
    _ = it τ e (τ (it τ i x)) := (it_comm τ e _).symm
    _ = it τ e (it τ i x) := by rw [ht]
    _ = x := h1

def Ls (y : A) : R := indK (toSemi K) (decide (code y = mo τ code q y))

theorem count1 (hinj : ∀ u v, code u = code v → u = v) (hper : ∀ x, it τ (q + 1) x = x)
    (hprim : ∀ y d, 0 < d → d < q + 1 → it τ d y = y → τ y = y) (x : A) (hx : τ x ≠ x) :
    sum (toSemi K) (fun i => Ls K τ code q (it τ i x)) (rng (q + 1)) = K.one := by
  obtain ⟨i0, hi0, e0⟩ := mnf_att' q (fun i => code (it τ i x))
  have hpt : ∀ i, i ∈ rng (q + 1) → Ls K τ code q (it τ i x) = K.mul (indK (toSemi K) (decide (i = i0))) K.one := by
    intro i hi
    have hi' := LibBinom.mem_rng hi
    show indK (toSemi K) (decide (code (it τ i x) = mo τ code q (it τ i x))) = _
    rw [mo_it τ code q hper x i]
    have hm : mo τ code q x = code (it τ i0 x) := e0
    rw [hm, LibGS.decide_congr (p := code (it τ i x) = code (it τ i0 x)) (q := i = i0)
      (fun h => by
        cases Nat.lt_or_ge i i0 with
        | inl hl => exact absurd (uniq τ code q hinj hper hprim x i i0 hl hi0 h) hx
        | inr hg =>
          cases Nat.lt_or_ge i0 i with
          | inl hl => exact absurd (uniq τ code q hinj hper hprim x i0 i hl hi' h.symm) hx
          | inr hg' => exact Nat.le_antisymm hg' hg)
      (fun h => by rw [h])]
    generalize indK (toSemi K) (decide (i = i0)) = d; lib_ring
  rw [sum_ext_mem (toSemi K) _ _ _ hpt]
  exact LibDetKernel.pick_rng K (q + 1) i0 hi0 (fun _ => K.one)

theorem sum_it (els : List A) (hperm : ∀ f : A → R, sum (toSemi K) f els = sum (toSemi K) (fun x => f (τ x)) els)
    (g : A → R) : ∀ i, sum (toSemi K) (fun x => g (it τ i x)) els = sum (toSemi K) g els
  | 0 => rfl
  | i + 1 => by
    refine Eq.trans ?_ (sum_it els hperm g i)
    refine Eq.trans ?_ (hperm (fun y => g (it τ i y))).symm
    exact sum_ext (toSemi K) _ _ (fun x => by show g (τ (it τ i x)) = g (it τ i (τ x)); rw [it_comm]) _

theorem H_it (H : A → R) (hH : ∀ x, H (τ x) = H x) (x : A) : ∀ i, H (it τ i x) = H x
  | 0 => rfl
  | i + 1 => (hH (it τ i x)).trans (H_it H hH x i)

/-- **Σ_x H x = Σ_{i ≤ q} Σ_x H x·[x is an orbit representative]**  (= (q+1)·Σ_x H x·Ls x). -/
theorem orbit_p (els : List A) (hinj : ∀ u v, code u = code v → u = v) (hper : ∀ x, it τ (q + 1) x = x)
    (hprim : ∀ y d, 0 < d → d < q + 1 → it τ d y = y → τ y = y)
    (hperm : ∀ f : A → R, sum (toSemi K) f els = sum (toSemi K) (fun x => f (τ x)) els)
    (H : A → R) (hH : ∀ x, H (τ x) = H x) (hfix : ∀ x, τ x = x → H x = K.zero) (hdec : DecidableEq A) :
    sum (toSemi K) H els
      = sum (toSemi K) (fun _ => sum (toSemi K) (fun x => K.mul (H x) (Ls K τ code q x)) els) (rng (q + 1)) := by
  have step1 : sum (toSemi K) H els
      = sum (toSemi K) (fun x => sum (toSemi K) (fun i => K.mul (H x) (Ls K τ code q (it τ i x))) (rng (q + 1))) els := by
    apply sum_ext (toSemi K); intro x
    refine Eq.trans ?_ (mul_sum (toSemi K) (H x) _ _)
    cases hdec (τ x) x with
    | isTrue h => rw [hfix x h]; show K.zero = K.mul K.zero _; generalize sum (toSemi K) (fun i => Ls K τ code q (it τ i x)) (rng (q + 1)) = S; lib_ring
    | isFalse h => rw [count1 K τ code q hinj hper hprim x h]; show H x = K.mul (H x) K.one; lib_ring
  rw [step1, sum_swap (toSemi K)]
  apply sum_ext (toSemi K); intro i
  refine Eq.trans (sum_ext (toSemi K) _ (fun x => (fun y => K.mul (H y) (Ls K τ code q y)) (it τ i x)) (fun x => by
    show K.mul (H x) _ = K.mul (H (it τ i x)) _; rw [H_it τ H hH x i]) _) ?_
  exact sum_it K τ els hperm (fun y => K.mul (H y) (Ls K τ code q y)) i

end LibOrbitP

#print axioms LibOrbitP.orbit_p

#print axioms LibOrbitP.it_comm
#print axioms LibOrbitP.it_add
#print axioms LibOrbitP.mn_le_l
#print axioms LibOrbitP.mn_le_r
#print axioms LibOrbitP.mn_mem
#print axioms LibOrbitP.mnf_le
#print axioms LibOrbitP.mnf_att
#print axioms LibOrbitP.mnf_att'
#print axioms LibOrbitP.mnf_eq
#print axioms LibOrbitP.mo_tau
#print axioms LibOrbitP.mo_it
#print axioms LibOrbitP.uniq
#print axioms LibOrbitP.count1
#print axioms LibOrbitP.sum_it
#print axioms LibOrbitP.H_it
