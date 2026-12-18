/-
  ns/Enst2D.lean — T37 goal G795cnB2-c (two-dimensional enstrophy, the triad sum): for a real (u(-k) = conj u(k)),
  divergence-free field of the two-dimensional form u_k = psi_k (-k_2, k_1, 0) (ns/Triad2D.sperp) and a list of
  modes L with the delta property of ns/TriZero, the triad sum weighted by |k|^2 = k_1^2 + k_2^2 vanishes:
      sum over k in L of |k|^2 (sum over p in L of term R u k p) = 0.
  This is the enstrophy analogue of ns/TriZero.tri_sum_zero (energy). Proof: the weighted sum is a triple sum
  over (p, q, r) with r = -(p + q) (as ns/TriZero.triple, the weight |r|^2 = |-k|^2 carried along); exchanging
  q and r and adding reduces each pair to the weight difference (ns/Triad2D.pair_w); relabelling the triple
  cyclically twice and adding the three forms gives the cyclic triad sum, which is zero (ns/Triad2D.cyc_zero);
  so 3 (2 S) = 0.
    dl_mul, dl_ext, lsum_mul       the delta and constant factors
    WW, FW, V3                     the weighted summands
    triple_w                       the weighted triad sum as a triple sum
    iffA, iffB                     the cyclic forms of r = -(p + q)
    cyc3                           cyclic relabelling of a triple sum
    third_zero                     3 S = 0 gives S = 0
    v3_zero                        the sum of the pair-reduced summands is zero
    enst_tri_zero                  the statement
  Lean 4 core plus ns/TriZero, ns/Triad2D. Proofs by hand.
-/
import ns.TriZero
import ns.Triad2D

namespace Enst2D
open LibRat LibRing LibInt GalerkinQ FlatV Triad TriVdot LsumPerm TriZero Triad2D

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem dl_mul (r x : K3) (c v : Q) : M c (dl r x v) = dl r x (M c v) := by
  unfold dl
  cases (inferInstance : Decidable (r = x)) with
  | isTrue h => rw [FlatU.ite_t _ _ h, FlatU.ite_t _ _ h]
  | isFalse h =>
    rw [FlatU.ite_f _ _ h, FlatU.ite_f _ _ h]
    lib_ring

theorem dl_ext (r x : K3) (v v' : Q) (h : r = x → v = v') : dl r x v = dl r x v' := by
  unfold dl
  cases (inferInstance : Decidable (r = x)) with
  | isTrue e => rw [FlatU.ite_t _ _ e, FlatU.ite_t _ _ e]; exact h e
  | isFalse e => rw [FlatU.ite_f _ _ e, FlatU.ite_f _ _ e]

theorem lsum_mul (c : Q) (f : K3 → Q) : ∀ l : List K3, M c (lsumK f l) = lsumK (fun x => M c (f x)) l
  | [] => by
    show M c ratR.zero = ratR.zero
    lib_ring
  | k :: l => by
    show M c (A (f k) (lsumK f l)) = A (M c (f k)) (lsumK (fun x => M c (f x)) l)
    rw [← lsum_mul c f l]
    lib_ring

/-- The weighted summand of the triple sum: [r = -(p + q)] w(r) tri q (u p) (u q) (u r). -/
def WW (u : K3 → V) (w : K3 → Q) (p q r : K3) : Q := dl r (kneg (kadd p q)) (M (w r) (tri q (u p) (u q) (u r)))

/-- The weighted summand before the change of variables. -/
def FW (u : K3 → V) (w : K3 → Q) (k p q : K3) : Q :=
  dl q (ksub k p) (M (w (kneg k)) (tri q (u p) (u q) (u (kneg k))))

/-- The pair-reduced summand: [r = -(p + q)] (w(r) - w(q)) tri q (u p) (u q) (u r). -/
def V3 (u : K3 → V) (w : K3 → Q) (p q r : K3) : Q :=
  dl r (kneg (kadd p q)) (M (A (w r) (N (w q))) (tri q (u p) (u q) (u r)))

section
variable (R : Nat) (L : List K3) (u : K3 → V) (w : K3 → Q)

theorem step_wa (hD : HD R L) (hR : ∀ k, vconj (u k) = u (kneg k)) (k p : K3) :
    M (w (kneg k)) (term R u k p) = lsumK (fun q => FW u w k p q) L := by
  rw [step_a R L u hD hR k p, lsum_mul]
  exact lsum_congr _ _ (fun q => dl_mul q (ksub k p) (w (kneg k)) (tri q (u p) (u q) (u (kneg k)))) L

theorem step_wb (hD : HD R L) (p q : K3) : lsumK (fun k => FW u w k p q) L = lsumK (fun r => WW u w p q r) L := by
  have h1 : lsumK (fun k => FW u w k p q) L
      = lsumK (fun k => dl k (kadd p q) (M (w (kneg k)) (tri q (u p) (u q) (u (kneg k))))) L :=
    lsum_congr (fun k => FW u w k p q) (fun k => dl k (kadd p q) (M (w (kneg k)) (tri q (u p) (u q) (u (kneg k)))))
      (fun k => dl_iff q (ksub k p) k (kadd p q) _ (iff1 q k p)) L
  rw [h1, hD (kadd p q) (fun k => M (w (kneg k)) (tri q (u p) (u q) (u (kneg k))))]
  unfold WW
  rw [hD (kneg (kadd p q)) (fun r => M (w r) (tri q (u p) (u q) (u r))), nbox]

/-- **The weighted triad sum is a triple sum.** -/
theorem triple_w (hD : HD R L) (hR : ∀ k, vconj (u k) = u (kneg k)) :
    lsumK (fun k => M (w (kneg k)) (lsumK (fun p => term R u k p) L)) L
      = lsumK (fun p => lsumK (fun q => lsumK (fun r => WW u w p q r) L) L) L := by
  have h1 : lsumK (fun k => M (w (kneg k)) (lsumK (fun p => term R u k p) L)) L
      = lsumK (fun k => lsumK (fun p => lsumK (fun q => FW u w k p q) L) L) L :=
    lsum_congr _ _ (fun k => (lsum_mul (w (kneg k)) (fun p => term R u k p) L).trans
      (lsum_congr _ _ (fun p => step_wa R L u w hD hR k p) L)) L
  have h2 : lsumK (fun k => lsumK (fun p => lsumK (fun q => FW u w k p q) L) L) L
      = lsumK (fun p => lsumK (fun k => lsumK (fun q => FW u w k p q) L) L) L :=
    lsum_swap (fun k p => lsumK (fun q => FW u w k p q) L) L L
  have h3 : lsumK (fun p => lsumK (fun k => lsumK (fun q => FW u w k p q) L) L) L
      = lsumK (fun p => lsumK (fun q => lsumK (fun k => FW u w k p q) L) L) L :=
    lsum_congr (fun p => lsumK (fun k => lsumK (fun q => FW u w k p q) L) L)
      (fun p => lsumK (fun q => lsumK (fun k => FW u w k p q) L) L)
      (fun p => lsum_swap (fun k q => FW u w k p q) L L) L
  have h4 : lsumK (fun p => lsumK (fun q => lsumK (fun k => FW u w k p q) L) L) L
      = lsumK (fun p => lsumK (fun q => lsumK (fun r => WW u w p q r) L) L) L :=
    lsum_congr2 (fun p q => lsumK (fun k => FW u w k p q) L) (fun p q => lsumK (fun r => WW u w p q r) L)
      (fun p q => step_wb R L u w hD p q) L L
  exact h1.trans (h2.trans (h3.trans h4))

end

/-- p = -(q + r) iff r = -(p + q). -/
theorem iffA (p q r : K3) : p = kneg (kadd q r) ↔ r = kneg (kadd p q) := by
  constructor
  · intro h
    rw [h]
    apply k_ext
    · show r.1 = -(-(q.1 + r.1) + q.1); lib_int
    · show r.2.1 = -(-(q.2.1 + r.2.1) + q.2.1); lib_int
    · show r.2.2 = -(-(q.2.2 + r.2.2) + q.2.2); lib_int
  · intro h
    rw [h]
    apply k_ext
    · show p.1 = -(q.1 + -(p.1 + q.1)); lib_int
    · show p.2.1 = -(q.2.1 + -(p.2.1 + q.2.1)); lib_int
    · show p.2.2 = -(q.2.2 + -(p.2.2 + q.2.2)); lib_int

/-- q = -(r + p) iff r = -(p + q). -/
theorem iffB (p q r : K3) : q = kneg (kadd r p) ↔ r = kneg (kadd p q) := by
  constructor
  · intro h
    rw [h]
    apply k_ext
    · show r.1 = -(p.1 + -(r.1 + p.1)); lib_int
    · show r.2.1 = -(p.2.1 + -(r.2.1 + p.2.1)); lib_int
    · show r.2.2 = -(p.2.2 + -(r.2.2 + p.2.2)); lib_int
  · intro h
    rw [h]
    apply k_ext
    · show q.1 = -(-(p.1 + q.1) + p.1); lib_int
    · show q.2.1 = -(-(p.2.1 + q.2.1) + p.2.1); lib_int
    · show q.2.2 = -(-(p.2.2 + q.2.2) + p.2.2); lib_int

/-- **Cyclic relabelling of a triple sum.** -/
theorem cyc3 (f : K3 → K3 → K3 → Q) (L : List K3) :
    lsumK (fun a => lsumK (fun b => lsumK (fun c => f b c a) L) L) L
      = lsumK (fun p => lsumK (fun q => lsumK (fun r => f p q r) L) L) L :=
  (lsum_swap (fun a b => lsumK (fun c => f b c a) L) L L).trans
    (lsum_congr _ _ (fun b => lsum_swap (fun a c => f b c a) L L) L)

theorem lsum_zero3 (f : K3 → K3 → K3 → Q) (h : ∀ p q r, f p q r = ratR.zero) (L : List K3) :
    lsumK (fun p => lsumK (fun q => lsumK (fun r => f p q r) L) L) L = ratR.zero :=
  lsum_zero' _ (fun p => lsum_zero' _ (fun q => lsum_zero' _ (fun r => h p q r) L) L) L

theorem lsum_congr3 (f g : K3 → K3 → K3 → Q) (h : ∀ p q r, f p q r = g p q r) (L : List K3) :
    lsumK (fun p => lsumK (fun q => lsumK (fun r => f p q r) L) L) L
      = lsumK (fun p => lsumK (fun q => lsumK (fun r => g p q r) L) L) L :=
  lsum_congr _ _ (fun p => lsum_congr _ _ (fun q => lsum_congr _ _ (fun r => h p q r) L) L) L

theorem three_ne : A (A ratR.one ratR.one) ratR.one ≠ ratR.zero := by
  intro h
  have e : (A (A ratR.one ratR.one) ratR.one).num = ratR.zero.num := congrArg Q.num h
  have e1 : Int.ofNat 3 = Int.ofNat 0 := e
  exact Int.noConfusion e1 (fun h2 => Nat.noConfusion h2)

theorem third_zero (S : Q) (h : A (A S S) S = ratR.zero) : S = ratR.zero := by
  have e : M (A (A ratR.one ratR.one) ratR.one) S = A (A S S) S := by lib_ring
  rw [← e] at h
  cases rat_noZD _ _ h with
  | inl h2 => exact absurd h2 three_ne
  | inr h2 => exact h2

/-- **The pair-reduced triple sum vanishes for two-dimensional data.** -/
theorem v3_zero (L : List K3) (u : K3 → V) (ψ : K3 → Cx) (hu : ∀ k, u k = sperp k (ψ k)) :
    lsumK (fun p => lsumK (fun q => lsumK (fun r => V3 u k2q p q r) L) L) L = ratR.zero := by
  apply third_zero
  generalize hS : lsumK (fun p => lsumK (fun q => lsumK (fun r => V3 u k2q p q r) L) L) L = S
  have c1 : S = lsumK (fun p => lsumK (fun q => lsumK (fun r => V3 u k2q q r p) L) L) L :=
    hS.symm.trans (cyc3 (fun p q r => V3 u k2q p q r) L).symm
  have c2 : S = lsumK (fun p => lsumK (fun q => lsumK (fun r => V3 u k2q r p q) L) L) L :=
    hS.symm.trans (cyc3 (fun p q r => V3 u k2q r p q) L)
  have e0 := lsum_add3 (fun p q r => V3 u k2q p q r) (fun p q r => V3 u k2q q r p) L
  rw [hS, ← c1] at e0
  have e1 := lsum_add3 (fun p q r => A (V3 u k2q p q r) (V3 u k2q q r p)) (fun p q r => V3 u k2q r p q) L
  rw [← e0, ← c2] at e1
  rw [e1]
  apply lsum_zero3
  intro p q r
  unfold V3
  rw [dl_iff p (kneg (kadd q r)) r (kneg (kadd p q)) _ (iffA p q r),
    dl_iff q (kneg (kadd r p)) r (kneg (kadd p q)) _ (iffB p q r), dl_add, dl_add]
  apply dl_zero
  intro hr
  rw [hu p, hu q, hu r]
  apply cyc_zero p q r (ψ p) (ψ q) (ψ r)
  · rw [hr]; show -(p.1 + q.1) = -p.1 - q.1; lib_int
  · rw [hr]; show -(p.2.1 + q.2.1) = -p.2.1 - q.2.1; lib_int

/-- **Two-dimensional enstrophy: the |k|^2-weighted triad sum vanishes.** -/
theorem enst_tri_zero (R : Nat) (L : List K3) (u : K3 → V) (ψ : K3 → Cx) (hD : HD R L)
    (hR : ∀ k, vconj (u k) = u (kneg k)) (hdiv : ∀ k, kdot k (u k) = cz) (hu : ∀ k, u k = sperp k (ψ k)) :
    lsumK (fun k => M (k2q (kneg k)) (lsumK (fun p => term R u k p) L)) L = ratR.zero := by
  apply half_zero
  have t := triple_w R L u k2q hD hR
  generalize lsumK (fun k => M (k2q (kneg k)) (lsumK (fun p => term R u k p) L)) L = S at t ⊢
  have t2 : S = lsumK (fun p => lsumK (fun q => lsumK (fun r => WW u k2q p r q) L) L) L :=
    t.trans (lsum_congr (fun p => lsumK (fun q => lsumK (fun r => WW u k2q p q r) L) L)
      (fun p => lsumK (fun q => lsumK (fun r => WW u k2q p r q) L) L)
      (fun p => lsum_swap (fun q r => WW u k2q p q r) L L) L)
  have pv : ∀ p q r, A (WW u k2q p q r) (WW u k2q p r q) = V3 u k2q p q r := by
    intro p q r
    unfold WW V3
    rw [dl_iff q (kneg (kadd p r)) r (kneg (kadd p q)) _ (iff2 p q r), dl_add]
    apply dl_ext
    intro hr
    apply pair_w (u p) (u q) (u r) p q r (hdiv p)
    · rw [hr]; show q.1 = -p.1 - -(p.1 + q.1); lib_int
    · rw [hr]; show q.2.1 = -p.2.1 - -(p.2.1 + q.2.1); lib_int
    · rw [hr]; show q.2.2 = -p.2.2 - -(p.2.2 + q.2.2); lib_int
  have e : A S S = lsumK (fun p => lsumK (fun q => lsumK (fun r => V3 u k2q p q r) L) L) L := by
    have e0 := lsum_add3 (fun p q r => WW u k2q p q r) (fun p q r => WW u k2q p r q) L
    rw [← t, ← t2] at e0
    exact e0.trans (lsum_congr3 _ _ pv L)
  rw [e]
  exact v3_zero L u ψ hu

end Enst2D

#print axioms Enst2D.dl_mul
#print axioms Enst2D.dl_ext
#print axioms Enst2D.lsum_mul
#print axioms Enst2D.step_wa
#print axioms Enst2D.step_wb
#print axioms Enst2D.triple_w
#print axioms Enst2D.iffA
#print axioms Enst2D.iffB
#print axioms Enst2D.cyc3
#print axioms Enst2D.lsum_zero3
#print axioms Enst2D.lsum_congr3
#print axioms Enst2D.three_ne
#print axioms Enst2D.third_zero
#print axioms Enst2D.v3_zero
#print axioms Enst2D.enst_tri_zero
