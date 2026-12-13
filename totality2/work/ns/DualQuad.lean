/-
  ns/DualQuad.lean — T37 goal NS-CN1c-9d2 (the dual coordinates of the nonlinearity are quadratic forms): for the
  field s(c) = Σ_{i<n} c_i E_i (ns/DualSum.sfield) and any box l,
    dual l (nonlin2 R (s c) (s c)) E q = quadF n b 0 c,   b i j = dual l (nonlin2 R E_i E_j) E q,
  the quadratic form of ns/BdLip (no linear part). With ns/BdLip.quad_lip this makes the map c ↦ P'_q(c)
  Lipschitz on bounded sets, the input of the lattice argument for NS-CN1.
    vdot_comm, vdot_vz_l, vdot_lin_l     the dot product in the first argument
    dual_congr, dual_sfield              linearity of dual in the field
    sum_sc, sum_zero_l                   sums of scalar multiples
    dual_nonlin                          the double sum
    dual_quad                            the statement
  Lean 4 core plus ns/Nonlin2E, ns/BdLip. Proofs by hand.
-/
import ns.Nonlin2E
import ns.BdLip

namespace DualQuad
open LibRat LibRing GalerkinQ FlatV AcuteSum LsumPerm Nonlin2 Nonlin2S Nonlin2E DualSum

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem vdot_comm (a b : V) : vdot a b = vdot b a := by
  show A (A (A (A (A (M a.x.re b.x.re) (M a.x.im b.x.im)) (M a.y.re b.y.re)) (M a.y.im b.y.im))
      (M a.z.re b.z.re)) (M a.z.im b.z.im)
    = A (A (A (A (A (M b.x.re a.x.re) (M b.x.im a.x.im)) (M b.y.re a.y.re)) (M b.y.im a.y.im))
      (M b.z.re a.z.re)) (M b.z.im a.z.im)
  lib_ring

theorem vdot_vz_l (b : V) : vdot vz b = ratR.zero := by
  rw [vdot_comm]
  exact vdot_vz b

theorem vdot_lin_l (a b : V) (r : Q) (e : V) :
    vdot (vadd a (vsc r b)) e = A (vdot a e) (M r (vdot b e)) := by
  rw [vdot_comm, vdot_add, vdot_sc, vdot_comm e a, vdot_comm e b]

theorem dual_congr (l : List K3) (m m' : K3 → V) (E : Nat → K3 → V) (q : Nat) (h : ∀ k, m k = m' k) :
    dual l m E q = dual l m' E q := by
  show lsumK (fun k => vdot (m k) (E q k)) l = lsumK (fun k => vdot (m' k) (E q k)) l
  exact lsum_congr _ _ (fun k => by rw [h k]) l

/-- **dual is linear in the field.** -/
theorem dual_sfield (l : List K3) (F E : Nat → K3 → V) (c : Nat → Q) (q : Nat) : ∀ n : Nat,
    dual l (sfield F c n) E q = sumQ (fun i => M (c i) (dual l (F i) E q)) n
  | 0 => by
    show lsumK (fun k => vdot vz (E q k)) l = ratR.zero
    rw [lsum_congr _ _ (fun k => vdot_vz_l (E q k)) l, lsum_zero l]
  | n + 1 => by
    show lsumK (fun k => vdot (vadd (sfield F c n k) (vsc (c n) (F n k))) (E q k)) l
      = A (sumQ (fun i => M (c i) (dual l (F i) E q)) n) (M (c n) (dual l (F n) E q))
    rw [lsum_congr _ _ (fun k => vdot_lin_l (sfield F c n k) (F n k) (c n) (E q k)) l, lsum_add,
      lsum_sc (c n) (fun k => vdot (F n k) (E q k)) l, ← dual_sfield l F E c q n]
    all_goals rfl

theorem sum_sc (r : Q) (f : Nat → Q) : ∀ n : Nat, M r (sumQ f n) = sumQ (fun i => M r (f i)) n
  | 0 => by
    show M r ratR.zero = ratR.zero
    lib_ring
  | n + 1 => by
    show M r (A (sumQ f n) (f n)) = A (sumQ (fun i => M r (f i)) n) (M r (f n))
    rw [← sum_sc r f n]
    lib_ring

theorem sum_zero_l (c : Nat → Q) : ∀ n : Nat, sumQ (fun i => M ratR.zero (c i)) n = ratR.zero
  | 0 => rfl
  | n + 1 => by
    show A (sumQ (fun i => M ratR.zero (c i)) n) (M ratR.zero (c n)) = ratR.zero
    rw [sum_zero_l c n]
    lib_ring

/-- The coefficient b i j of the quadratic form. -/
def bco (R : Nat) (l : List K3) (E : Nat → K3 → V) (q i j : Nat) : Q := dual l (nonlin2 R (E i) (E j)) E q

/-- **The double sum.** -/
theorem dual_nonlin (R : Nat) (l : List K3) (E : Nat → K3 → V) (c : Nat → Q) (n q : Nat) :
    dual l (nonlin2 R (sfield E c n) (sfield E c n)) E q
      = sumQ (fun i => M (c i) (sumQ (fun j => M (c j) (bco R l E q i j)) n)) n := by
  rw [dual_congr l _ _ E q (fun k => exp12 R E c n k)]
  rw [dual_sfield l _ E c q n]
  exact BdLip.sum_congr _ _ (fun i => by rw [dual_sfield l _ E c q n]; all_goals rfl) n

/-- **The dual coordinate of the nonlinearity is a quadratic form in c.** -/
theorem dual_quad (R : Nat) (l : List K3) (E : Nat → K3 → V) (c : Nat → Q) (n q : Nat) :
    dual l (nonlin2 R (sfield E c n) (sfield E c n)) E q
      = BdLip.quadF n (bco R l E q) (fun _ => ratR.zero) c := by
  rw [dual_nonlin]
  show sumQ (fun i => M (c i) (sumQ (fun j => M (c j) (bco R l E q i j)) n)) n
    = A (sumQ (fun i => sumQ (fun j => M (bco R l E q i j) (M (c i) (c j))) n) n)
        (sumQ (fun i => M ratR.zero (c i)) n)
  rw [sum_zero_l c n]
  have h : ∀ i, M (c i) (sumQ (fun j => M (c j) (bco R l E q i j)) n)
      = sumQ (fun j => M (bco R l E q i j) (M (c i) (c j))) n := by
    intro i
    rw [sum_sc (c i) _ n]
    exact BdLip.sum_congr _ _ (fun j => by lib_ring) n
  rw [BdLip.sum_congr _ _ h n]
  lib_ring

end DualQuad

#print axioms DualQuad.vdot_comm
#print axioms DualQuad.vdot_vz_l
#print axioms DualQuad.vdot_lin_l
#print axioms DualQuad.dual_congr
#print axioms DualQuad.dual_sfield
#print axioms DualQuad.sum_sc
#print axioms DualQuad.sum_zero_l
#print axioms DualQuad.bco
#print axioms DualQuad.dual_nonlin
#print axioms DualQuad.dual_quad
