/-
  lang/RootsConst — T49 (O3') (i') (b): **x ∈ S[C_ℓ] vanishing at ℓ − 1 points with unit differences has constant
  coefficients**. ℓ = m + 1, f : 𝔽_ℓ → S the coefficients, rs = the points (e.g. z^c, c = 1..ℓ − 1, in ℤ/p^k):
  each r ∈ rs has r^ℓ = 1 and r − 1 a unit, Σ_b f(b) r^b = 0, and rs has pairwise unit differences. Then
    g := f − f(ℓ − 1):  g(ℓ − 1) = 0 and Σ_b g(b) r^b = 0 (GsUnit: Σ_b r^b = 0)
    zeros_cl            Zeros (cl g k) ⇒ g(j) = 0 for j < k
    roots_const         f(j) = f(ℓ − 1) for every j < ℓ − 1        (UnitRoots on cl g (ℓ − 1), CoefList.ev_cl)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.CoefList
import lang.GsUnit

namespace RootsConst

open FTAChain ZMod YMChain FiniteRecChain Frobenius RootBound UnitRoots CoefList

variable {S : Type} (E : DetChain.CRing S) (m : Nat)

/-- the hypotheses on each point r. -/
def PtOK (f : Zp m → S) : List S → Prop
  | [] => True
  | r :: rs => (pw E r (m + 1) = E.one ∧ (∃ w, E.mul (E.add r (E.neg E.one)) w = E.one) ∧
      sumK E (fun b => E.mul (f b) (pw E r b.val)) (CMInert.allZ m (m + 1)) = E.zero) ∧ PtOK f rs

theorem zeros_cl (g : Zp m → S) : ∀ k, Zeros E (cl m g k) → ∀ j, j < k → g (mk m j) = E.zero
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | k + 1, ⟨h0, h1⟩, j, hj => by
    cases Nat.lt_or_ge j k with
    | inl hlt => exact zeros_cl g k h1 j hlt
    | inr hge =>
      have hjk : j = k := Nat.le_antisymm (Nat.le_of_lt_succ hj) hge
      rw [hjk]; exact h0

theorem sum_sub (f : Zp m → S) (c : S) (r : S) : ∀ l : List (Zp m),
    sumK E (fun b => E.mul (E.add (f b) (E.neg c)) (pw E r b.val)) l
      = E.add (sumK E (fun b => E.mul (f b) (pw E r b.val)) l) (E.neg (E.mul c (sumK E (fun b => pw E r b.val) l)))
  | [] => by show E.zero = E.add E.zero (E.neg (E.mul c E.zero)); lib_ring
  | b :: l => by
    show E.add (E.mul (E.add (f b) (E.neg c)) (pw E r b.val)) (sumK E (fun b => E.mul (E.add (f b) (E.neg c)) (pw E r b.val)) l)
      = E.add (E.add (E.mul (f b) (pw E r b.val)) (sumK E (fun b => E.mul (f b) (pw E r b.val)) l))
          (E.neg (E.mul c (E.add (pw E r b.val) (sumK E (fun b => pw E r b.val) l))))
    rw [sum_sub f c r l]
    generalize sumK E (fun b => E.mul (f b) (pw E r b.val)) l = X
    generalize sumK E (fun b => pw E r b.val) l = Y
    lib_ring

/-- Σ_(b ∈ allZ n) r^b = Σ_(i<n) r^i. -/
theorem sum_pows (r : S) : ∀ n, n ≤ m + 1 → sumK E (fun b => pw E r b.val) (CMInert.allZ m n) = CycChar.gs E r n
  | 0, _ => rfl
  | n + 1, h => by
    show sumK E (fun b => pw E r b.val) (CMInert.allZ m n ++ [mk m n]) = E.add (pw E r n) (CycChar.gs E r n)
    rw [CMInert.sumK_app', sum_pows r n (Nat.le_trans (Nat.le_succ n) h)]
    show E.add (CycChar.gs E r n) (E.add (pw E r (mk m n).val) E.zero) = _
    have hv : (mk m n).val = n := md_small m n h
    rw [hv]
    lib_ring

theorem roots_g (f : Zp m → S) : ∀ rs : List S, PtOK E m f rs →
    AllRoot E (cl m (fun b => E.add (f b) (E.neg (f (mk m m)))) (m + 1)) rs
  | [], _ => trivial
  | r :: rs, ⟨⟨hr, ⟨w, hw⟩, hs⟩, hrs⟩ => by
    refine ⟨?_, roots_g f rs hrs⟩
    rw [ev_cl E m _ r (m + 1) (Nat.le_refl _)]
    show sumK E (fun b => E.mul (E.add (f b) (E.neg (f (mk m m)))) (pw E r b.val)) (CMInert.allZ m (m + 1)) = E.zero
    rw [sum_sub, hs, sum_pows E m r (m + 1) (Nat.le_refl _),
      GsUnit.gs_unit E r w hw (m + 1) hr]
    lib_ring

/-- **constant coefficients**: f(j) = f(ℓ − 1) for j < ℓ − 1. -/
theorem roots_const (f : Zp m → S) (m' : Nat) (hm : m = m' + 1) (rs : List S) (hl : rs.length = m)
    (hu : UDist E rs) (hp : PtOK E m f rs) : ∀ j, j < m → f (mk m j) = f (mk m m) := by
  intro j hj
  have hg := roots_g E m f rs hp
  -- cl g (m + 1) = g(m) :: cl g m, and g(m) = 0, so evH r (cl g m) = 0 at every r
  have hg0 : E.add (f (mk m m)) (E.neg (f (mk m m))) = E.zero := by lib_ring
  have hroot : AllRoot E (cl m (fun b => E.add (f b) (E.neg (f (mk m m)))) m) rs := by
    have key : ∀ rs' : List S, AllRoot E (cl m (fun b => E.add (f b) (E.neg (f (mk m m)))) (m + 1)) rs' →
        AllRoot E (cl m (fun b => E.add (f b) (E.neg (f (mk m m)))) m) rs' := by
      intro rs'
      induction rs' with
      | nil => intro _; trivial
      | cons r rs' ih =>
        intro ⟨h1, h2⟩
        refine ⟨?_, ih h2⟩
        have e : evH E r (cl m (fun b => E.add (f b) (E.neg (f (mk m m)))) (m + 1))
            = E.add (E.mul (E.add (f (mk m m)) (E.neg (f (mk m m))))
                (pw E r (cl m (fun b => E.add (f b) (E.neg (f (mk m m)))) m).length))
              (evH E r (cl m (fun b => E.add (f b) (E.neg (f (mk m m)))) m)) := rfl
        rw [e, hg0] at h1
        exact (show evH E r (cl m (fun b => E.add (f b) (E.neg (f (mk m m)))) m)
            = E.add (E.mul E.zero (pw E r (cl m (fun b => E.add (f b) (E.neg (f (mk m m)))) m).length))
              (evH E r (cl m (fun b => E.add (f b) (E.neg (f (mk m m)))) m)) by lib_ring).trans h1
    exact key rs hg
  subst hm
  have hz := unit_roots E m' (E.add (f (mk (m' + 1) m')) (E.neg (f (mk (m' + 1) (m' + 1)))))
    (cl (m' + 1) (fun b => E.add (f b) (E.neg (f (mk (m' + 1) (m' + 1))))) m') (len_cl (m' + 1) _ m') rs hl hu hroot
  have hzero := zeros_cl E (m' + 1) (fun b => E.add (f b) (E.neg (f (mk (m' + 1) (m' + 1))))) (m' + 1) hz j hj
  calc f (mk (m' + 1) j)
      = E.add (E.add (f (mk (m' + 1) j)) (E.neg (f (mk (m' + 1) (m' + 1))))) (f (mk (m' + 1) (m' + 1))) := by lib_ring
    _ = E.add E.zero (f (mk (m' + 1) (m' + 1))) := by rw [hzero]
    _ = f (mk (m' + 1) (m' + 1)) := by lib_ring

end RootsConst

#print axioms RootsConst.zeros_cl
#print axioms RootsConst.sum_sub
#print axioms RootsConst.sum_pows
#print axioms RootsConst.roots_g
#print axioms RootsConst.roots_const
