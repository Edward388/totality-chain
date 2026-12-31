/-
  lib/Chebyshev.lean — T46 shared library, cycle 10: expectations of finite probabilities and correlation inequalities.

  For a weighted list l = [(w₁, f₁, g₁), …] (wᵢ ≥ 0, unnormalized measure):
      Z = Σw,  F = Σwf,  G = Σwg,  H = Σwfg        (expectations are F/Z etc.; written in multiplied form, without division)
    cov_identity   Z·H − F·G = Σ_{i<j} wᵢwⱼ (fᵢ − fⱼ)(gᵢ − gⱼ)        (any commutative ring)
    chebyshev      if f, g are similarly ordered ((fᵢ−fⱼ)(gᵢ−gⱼ) ≥ 0 for all i<j)
                   Z·H ≥ F·G,  i.e. E[fg] ≥ E[f]E[g]   (1-dimensional version of FKG / Harris, GKS on a total order)
    variance       Z·Σwf² ≥ F²   (variance ≥ 0)
    linearity      Σw(af + bg) = aF + bG
  The positive cone is LibCS.Pos of lib/CauchySchwarz.

  Lean 4 core only, proofs by hand, no axioms. Ring computations via lib_ring.
-/
import lib.CauchySchwarz

namespace LibCheb
open DetChain LibRing LibCS

variable {R : Type} (K : CRing R)

/-- A single point: (weight, f, g). -/
abbrev Pt (R : Type) := R × R × R

def sZ : List (Pt R) → R
  | [] => K.zero
  | t :: l => K.add t.1 (sZ l)

def sF : List (Pt R) → R
  | [] => K.zero
  | t :: l => K.add (K.mul t.1 t.2.1) (sF l)

def sG : List (Pt R) → R
  | [] => K.zero
  | t :: l => K.add (K.mul t.1 t.2.2) (sG l)

def sH : List (Pt R) → R
  | [] => K.zero
  | t :: l => K.add (K.mul t.1 (K.mul t.2.1 t.2.2)) (sH l)

/-- A term of the form w(f − f_q)(g − g_q). -/
def term (t q : Pt R) : R := K.mul (K.mul t.1 q.1) (K.mul (sub K t.2.1 q.2.1) (sub K t.2.2 q.2.2))

def cross (t : Pt R) : List (Pt R) → R
  | [] => K.zero
  | q :: l => K.add (term K t q) (cross t l)

def pairs : List (Pt R) → R
  | [] => K.zero
  | t :: l => K.add (cross K t l) (pairs l)

theorem cross_eq (t : Pt R) : ∀ l : List (Pt R),
    cross K t l = K.mul t.1 (K.add (sub K (K.mul (K.mul t.2.1 t.2.2) (sZ K l)) (K.add (K.mul t.2.1 (sG K l)) (K.mul t.2.2 (sF K l)))) (sH K l))
  | [] => by
    show K.zero = K.mul t.1 (K.add (sub K (K.mul (K.mul t.2.1 t.2.2) K.zero) (K.add (K.mul t.2.1 K.zero) (K.mul t.2.2 K.zero))) K.zero)
    lib_ring
  | q :: l => by
    show K.add (K.mul (K.mul t.1 q.1) (K.mul (sub K t.2.1 q.2.1) (sub K t.2.2 q.2.2))) (cross K t l)
      = K.mul t.1 (K.add (sub K (K.mul (K.mul t.2.1 t.2.2) (K.add q.1 (sZ K l)))
          (K.add (K.mul t.2.1 (K.add (K.mul q.1 q.2.2) (sG K l))) (K.mul t.2.2 (K.add (K.mul q.1 q.2.1) (sF K l)))))
          (K.add (K.mul q.1 (K.mul q.2.1 q.2.2)) (sH K l)))
    rw [cross_eq t l]; lib_ring

/-- **Covariance identity.** -/
theorem cov_identity : ∀ l : List (Pt R),
    sub K (K.mul (sZ K l) (sH K l)) (K.mul (sF K l) (sG K l)) = pairs K l
  | [] => by show sub K (K.mul K.zero K.zero) (K.mul K.zero K.zero) = K.zero; lib_ring
  | t :: l => by
    show sub K (K.mul (K.add t.1 (sZ K l)) (K.add (K.mul t.1 (K.mul t.2.1 t.2.2)) (sH K l)))
        (K.mul (K.add (K.mul t.1 t.2.1) (sF K l)) (K.add (K.mul t.1 t.2.2) (sG K l)))
      = K.add (cross K t l) (pairs K l)
    rw [cross_eq, ← cov_identity l]; lib_ring

/-- Similar ordering: (fᵢ − fⱼ)(gᵢ − gⱼ) ≥ 0 for all i < j, and weights ≥ 0. -/
def Sim (P : Pos K) : List (Pt R) → Prop
  | [] => True
  | t :: l => P.nn t.1 ∧ (∀ q, q ∈ l → P.nn (K.mul (sub K t.2.1 q.2.1) (sub K t.2.2 q.2.2))) ∧ Sim P l

theorem sim_w (P : Pos K) : ∀ l, Sim K P l → ∀ q, q ∈ l → P.nn q.1
  | [], _, _, hq => nomatch hq
  | _ :: _, h, _, .head _ => h.1
  | _ :: l, h, q, .tail _ hq => sim_w P l h.2.2 q hq

theorem nn_cross (P : Pos K) (t : Pt R) (ht : P.nn t.1) : ∀ l, (∀ q, q ∈ l → P.nn q.1) →
    (∀ q, q ∈ l → P.nn (K.mul (sub K t.2.1 q.2.1) (sub K t.2.2 q.2.2))) → P.nn (cross K t l)
  | [], _, _ => P.nn_zero
  | q :: l, hw, hs => P.nn_add _ _
      (P.nn_mul _ _ (P.nn_mul _ _ ht (hw q (.head l))) (hs q (.head l)))
      (nn_cross P t ht l (fun r hr => hw r (.tail q hr)) (fun r hr => hs r (.tail q hr)))

theorem nn_pairs (P : Pos K) : ∀ l, Sim K P l → P.nn (pairs K l)
  | [], _ => P.nn_zero
  | t :: l, h => P.nn_add _ _ (nn_cross K P t h.1 l (sim_w K P l h.2.2) h.2.1) (nn_pairs P l h.2.2)

/-- **Chebyshev / 1-dimensional FKG.** E[fg] ≥ E[f]E[g] (multiplied form: Z·H − F·G ≥ 0). -/
theorem chebyshev (P : Pos K) (l : List (Pt R)) (h : Sim K P l) :
    P.nn (sub K (K.mul (sZ K l) (sH K l)) (K.mul (sF K l) (sG K l))) := by
  rw [cov_identity]; exact nn_pairs K P l h

/-- The list with f = g. -/
def diag (l : List (R × R)) : List (Pt R) := l.map (fun p => (p.1, p.2, p.2))

theorem mem_diag {q : Pt R} : ∀ {l : List (R × R)}, q ∈ diag l → ∃ p, p ∈ l ∧ q = (p.1, p.2, p.2)
  | [], h => by change q ∈ ([] : List (Pt R)) at h; exact nomatch h
  | p :: l, h => by
    change q ∈ (p.1, p.2, p.2) :: diag l at h
    cases h with
    | head => exact ⟨p, .head _, rfl⟩
    | tail _ h' =>
      obtain ⟨r, hr, e⟩ := mem_diag (l := l) h'
      exact ⟨r, .tail p hr, e⟩

theorem sim_diag (P : Pos K) : ∀ l : List (R × R), (∀ p, p ∈ l → P.nn p.1) → Sim K P (diag l)
  | [], _ => trivial
  | p :: l, hw => ⟨hw p (.head l), fun q hq => by
      obtain ⟨r, _, e⟩ := mem_diag hq
      rw [e]; exact P.nn_sq _, sim_diag P l (fun q hq => hw q (.tail p hq))⟩

theorem sG_diag : ∀ l : List (R × R), sG K (diag l) = sF K (diag l)
  | [] => rfl
  | p :: l => by
    show K.add (K.mul p.1 p.2) (sG K (diag l)) = K.add (K.mul p.1 p.2) (sF K (diag l))
    rw [sG_diag l]

/-- **Variance ≥ 0.** Z·Σwf² ≥ (Σwf)². -/
theorem variance (P : Pos K) (l : List (R × R)) (hw : ∀ p, p ∈ l → P.nn p.1) :
    P.nn (sub K (K.mul (sZ K (diag l)) (sH K (diag l))) (K.mul (sF K (diag l)) (sF K (diag l)))) := by
  have h := chebyshev K P (diag l) (sim_diag K P l hw)
  rw [sG_diag] at h; exact h

/-- **Linearity.** Σw(af + bg) = aF + bG. -/
theorem linearity (a b : R) : ∀ l : List (Pt R),
    sF K (l.map (fun t => (t.1, K.add (K.mul a t.2.1) (K.mul b t.2.2), t.2.2)))
      = K.add (K.mul a (sF K l)) (K.mul b (sG K l))
  | [] => by show K.zero = K.add (K.mul a K.zero) (K.mul b K.zero); lib_ring
  | t :: l => by
    show K.add (K.mul t.1 (K.add (K.mul a t.2.1) (K.mul b t.2.2)))
        (sF K (l.map (fun t => (t.1, K.add (K.mul a t.2.1) (K.mul b t.2.2), t.2.2))))
      = K.add (K.mul a (K.add (K.mul t.1 t.2.1) (sF K l))) (K.mul b (K.add (K.mul t.1 t.2.2) (sG K l)))
    rw [linearity a b l]; lib_ring

end LibCheb

#print axioms LibCheb.cov_identity
#print axioms LibCheb.chebyshev
#print axioms LibCheb.variance
#print axioms LibCheb.linearity

#print axioms LibCheb.cross_eq
#print axioms LibCheb.sim_w
#print axioms LibCheb.nn_cross
#print axioms LibCheb.nn_pairs
#print axioms LibCheb.mem_diag
#print axioms LibCheb.sim_diag
#print axioms LibCheb.sG_diag
