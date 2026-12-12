/-
  lib/ResDvdRoot.lean — T46 shared library: for f monic of degree m' + 1 with f(α) = 0 (α in any commutative
  ring), g(α) divides Res_n(f, g) for every g of degree ≤ n.  The powers of α form an eigenvector of the row
  companion matrix (lib/DetCompanion.comp_eig), so g(α) | det g(C_f) (lib/NormDvd.norm_poly_dvd), and
  det g(C_f) = ± Res_n(f, g) (lib/NormResGen.norm_res_gen).
    root_hP          f(α) = 0 ⇒ α^(m'+1) = −Σ_(k ≤ m') f_k α^k
    res_root_dvd     ∃ w, Res_n(f, g) = g(α) · w
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormResGen
import lib.NormDvd

namespace LibResDvdRoot
open DetChain LibRing LibSum LibSemi LibDet LibPoly LibSylvRes LibDetCompanion LibDetEigOps LibResSwap LibNormResGen

variable {R : Type} (K : CRing R)

theorem root_hP (m' : Nat) (f : List R) (hf : f.length = m' + 2) (hm : cf K f (m' + 1) = K.one) (α : R)
    (hα : ev K f α = K.zero) :
    pw K α (m' + 1) = K.neg (sum (toSemi K) (fun k => K.mul (cf K f k) (pw K α k)) (rng (m' + 1))) := by
  have h := LibNormComp.fval_ev K m' f hf hm α
  rw [hα] at h
  have h' : K.add (pw K α (m' + 1)) (sum (toSemi K) (fun k => K.mul (cf K f k) (pw K α k)) (rng (m' + 1))) = K.zero := h
  calc pw K α (m' + 1)
      = K.add (K.add (pw K α (m' + 1)) (sum (toSemi K) (fun k => K.mul (cf K f k) (pw K α k)) (rng (m' + 1))))
          (K.neg (sum (toSemi K) (fun k => K.mul (cf K f k) (pw K α k)) (rng (m' + 1)))) := by lib_ring
    _ = K.add K.zero (K.neg (sum (toSemi K) (fun k => K.mul (cf K f k) (pw K α k)) (rng (m' + 1)))) := by rw [h']
    _ = _ := by lib_ring

/-- **g(α) | Res_n(f, g)** when f(α) = 0, f monic of degree m' + 1, deg g ≤ n. -/
theorem res_root_dvd (n m' : Nat) (f g : List R) (hf : f.length = m' + 2) (hm : cf K f (m' + 1) = K.one)
    (hg : g.length ≤ n + 1) (α : R) (hα : ev K f α = K.zero) :
    Exists fun w => det K (n + (m' + 1)) (sylv K n f g) = K.mul (ev K g α) w := by
  have eig := comp_eig K (m' + 1) (cf K f) α (root_hP K m' f hf hm α hα)
  obtain ⟨w, hw⟩ := LibNormDvd.norm_poly_dvd K m' (comp K (m' + 1) (cf K f)) α (pw K α) eig rfl g
  rw [norm_res_gen K n m' f g hf hm hg] at hw
  have hs : K.mul (pw K (sg K (n + m')) n) (pw K (sg K (n + m')) n) = K.one := by
    rw [sg_pw, sg_sq]
  refine ⟨K.mul (pw K (sg K (n + m')) n) w, ?_⟩
  calc det K (n + (m' + 1)) (sylv K n f g)
      = K.mul (K.mul (pw K (sg K (n + m')) n) (pw K (sg K (n + m')) n)) (det K (n + (m' + 1)) (sylv K n f g)) := by
        rw [hs]; lib_ring
    _ = K.mul (pw K (sg K (n + m')) n) (K.mul (pw K (sg K (n + m')) n) (det K (n + (m' + 1)) (sylv K n f g))) := by lib_ring
    _ = K.mul (pw K (sg K (n + m')) n) (K.mul (ev K g α) w) := by rw [hw]
    _ = _ := by lib_ring

end LibResDvdRoot

#print axioms LibResDvdRoot.root_hP
#print axioms LibResDvdRoot.res_root_dvd
