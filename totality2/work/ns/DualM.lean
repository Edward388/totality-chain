/-
  ns/DualM.lean — T37 goal NS-CN1c-9d3 (the dual coordinates of the midpoint field): for s = s(c) = Σ_{i<n} c_i E_i
  (ns/DualSum.sfield), r = h/2 and the midpoint field m = ns/CNZero.mfield R ν h a s,
    dual l m E q = quadF n B L c − dual l a E q,
      B i j = −r · dual l (nonlin2 R E_i E_j) E q,
      L i   = dual l E_i E q + r · dual l (ν|k|^2 E_i) E q,
  so every dual coordinate P'_q(c) is a quadratic form in c plus a constant (ns/BdLip.quadF), the shape that
  ns/BdLip.quad_lip turns into a Lipschitz bound on boxes.
    vdot_neg, vdot_m           the dot product with the midpoint field, pointwise
    lsum_lin5                  the box sum of that combination
    dual_m                     dual of the midpoint field through four duals
    vsc_sfield                 a mode-dependent scalar through sfield
    sum_add, dd_eq, lin_eq     sums of combinations
    dual_mfield                the statement
  Lean 4 core plus ns/DualQuad, ns/CNZero. Proofs by hand.
-/
import ns.DualQuad

namespace DualM
open LibRat LibRing GalerkinQ GalerkinCN FlatV AcuteSum LsumPerm Nonlin2 Nonlin2S Nonlin2E DualSum DualQuad CNZero

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem vdot_neg (a b : V) : vdot a (vneg b) = N (vdot a b) := by
  have t : vdot a (vneg b) = M (N ratR.one) (vdot a b) := vdot_sc (negQ oneQ) a b
  rw [t]
  lib_ring

/-- **The dot product with the midpoint field, pointwise.** -/
theorem vdot_m (R : Nat) (ν h : Q) (a s : K3 → V) (k : K3) (e : V) :
    vdot (mfield R ν h a s k) e
      = A (A (vdot (s k) e) (N (vdot (a k) e)))
          (N (M (mulQ halfQ h) (A (vdot (nonlin R s k) e) (N (vdot (vsc (mulQ ν (k2 k)) (s k)) e))))) := by
  have em : mfield R ν h a s k = vadd (vadd (s k) (vneg (a k))) (vneg (vsc (mulQ halfQ h)
      (vadd (nonlin R s k) (vneg (vsc (mulQ ν (k2 k)) (s k)))))) := rfl
  rw [vdot_comm (mfield R ν h a s k) e, em]
  rw [vdot_add e (vadd (s k) (vneg (a k))), vdot_add e (s k) (vneg (a k)), vdot_neg e (a k),
    vdot_neg e (vsc (mulQ halfQ h) (vadd (nonlin R s k) (vneg (vsc (mulQ ν (k2 k)) (s k))))),
    vdot_sc (mulQ halfQ h) e (vadd (nonlin R s k) (vneg (vsc (mulQ ν (k2 k)) (s k)))),
    vdot_add e (nonlin R s k), vdot_neg e (vsc (mulQ ν (k2 k)) (s k)),
    vdot_comm e (s k), vdot_comm e (a k), vdot_comm e (nonlin R s k), vdot_comm e (vsc (mulQ ν (k2 k)) (s k))]

theorem lsum_lin5 (x y z u : K3 → Q) (r : Q) : ∀ l : List K3,
    lsumK (fun k => A (A (x k) (N (y k))) (N (M r (A (z k) (N (u k)))))) l
      = A (A (lsumK x l) (N (lsumK y l))) (N (M r (A (lsumK z l) (N (lsumK u l)))))
  | [] => by
    show ratR.zero = A (A ratR.zero (N ratR.zero)) (N (M r (A ratR.zero (N ratR.zero))))
    lib_ring
  | k :: l => by
    show A (A (A (x k) (N (y k))) (N (M r (A (z k) (N (u k))))))
        (lsumK (fun k => A (A (x k) (N (y k))) (N (M r (A (z k) (N (u k)))))) l)
      = A (A (A (x k) (lsumK x l)) (N (A (y k) (lsumK y l))))
          (N (M r (A (A (z k) (lsumK z l)) (N (A (u k) (lsumK u l))))))
    rw [lsum_lin5 x y z u r l]
    lib_ring

/-- **dual of the midpoint field through four duals.** -/
theorem dual_m (R : Nat) (ν h : Q) (a s : K3 → V) (l : List K3) (E : Nat → K3 → V) (q : Nat) :
    dual l (mfield R ν h a s) E q
      = A (A (dual l s E q) (N (dual l a E q)))
          (N (M (mulQ halfQ h) (A (dual l (nonlin R s) E q) (N (dual l (fun k => vsc (mulQ ν (k2 k)) (s k)) E q))))) :=
  (lsum_congr _ _ (fun k => vdot_m R ν h a s k (E q k)) l).trans
    (lsum_lin5 (fun k => vdot (s k) (E q k)) (fun k => vdot (a k) (E q k)) (fun k => vdot (nonlin R s k) (E q k))
      (fun k => vdot (vsc (mulQ ν (k2 k)) (s k)) (E q k)) (mulQ halfQ h) l)

theorem vsc_vsc_comm (r t : Q) (e : V) : vsc r (vsc t e) = vsc t (vsc r e) := by
  show (⟨csc r (csc t e.x), csc r (csc t e.y), csc r (csc t e.z)⟩ : V)
    = ⟨csc t (csc r e.x), csc t (csc r e.y), csc t (csc r e.z)⟩
  rw [csc_comm r t e.x, csc_comm r t e.y, csc_comm r t e.z]

/-- A mode-dependent scalar passes through sfield. -/
theorem vsc_sfield (w : K3 → Q) (E : Nat → K3 → V) (c : Nat → Q) : ∀ (n : Nat) (k : K3),
    vsc (w k) (sfield E c n k) = sfield (fun i k' => vsc (w k') (E i k')) c n k
  | 0, _ => vz_sc _
  | n + 1, k => by
    show vsc (w k) (vadd (sfield E c n k) (vsc (c n) (E n k)))
      = vadd (sfield (fun i k' => vsc (w k') (E i k')) c n k) (vsc (c n) (vsc (w k) (E n k)))
    rw [vsc_add, vsc_sfield w E c n k, vsc_vsc_comm]

theorem sum_add (f g : Nat → Q) : ∀ n : Nat, sumQ (fun i => A (f i) (g i)) n = A (sumQ f n) (sumQ g n)
  | 0 => by
    show ratR.zero = A ratR.zero ratR.zero
    lib_ring
  | n + 1 => by
    show A (sumQ (fun i => A (f i) (g i)) n) (A (f n) (g n)) = A (A (sumQ f n) (f n)) (A (sumQ g n) (g n))
    rw [sum_add f g n]
    lib_ring

theorem dd_eq (r : Q) (b : Nat → Nat → Q) (c : Nat → Q) (n : Nat) :
    sumQ (fun i => sumQ (fun j => M (N (M r (b i j))) (M (c i) (c j))) n) n
      = N (M r (sumQ (fun i => sumQ (fun j => M (b i j) (M (c i) (c j))) n) n)) := by
  have e : N (M r (sumQ (fun i => sumQ (fun j => M (b i j) (M (c i) (c j))) n) n))
      = M (N r) (sumQ (fun i => sumQ (fun j => M (b i j) (M (c i) (c j))) n) n) := by lib_ring
  rw [e, sum_sc (N r) _ n]
  refine BdLip.sum_congr _ _ (fun i => ?_) n
  rw [sum_sc (N r) _ n]
  exact BdLip.sum_congr _ _ (fun j => by lib_ring) n

theorem lin_eq (r : Q) (d v c : Nat → Q) (n : Nat) :
    sumQ (fun i => M (A (d i) (M r (v i))) (c i)) n
      = A (sumQ (fun i => M (c i) (d i)) n) (M r (sumQ (fun i => M (c i) (v i)) n)) := by
  rw [sum_sc r _ n, ← sum_add]
  exact BdLip.sum_congr _ _ (fun i => by lib_ring) n

/-- The quadratic coefficients of P'_q. -/
def bM (R : Nat) (h : Q) (l : List K3) (E : Nat → K3 → V) (q i j : Nat) : Q :=
  N (M (mulQ halfQ h) (bco R l E q i j))

/-- The linear coefficients of P'_q. -/
def lM (ν h : Q) (l : List K3) (E : Nat → K3 → V) (q i : Nat) : Q :=
  A (dual l (E i) E q) (M (mulQ halfQ h) (dual l (fun k => vsc (mulQ ν (k2 k)) (E i k)) E q))

/-- **Every dual coordinate of the midpoint field is a quadratic form in c plus a constant.** -/
theorem dual_mfield (R : Nat) (ν h : Q) (a : K3 → V) (l : List K3) (E : Nat → K3 → V) (c : Nat → Q) (n q : Nat) :
    dual l (mfield R ν h a (sfield E c n)) E q
      = A (BdLip.quadF n (bM R h l E q) (lM ν h l E q) c) (N (dual l a E q)) := by
  rw [dual_m]
  have hs := dual_sfield l E E c q n
  have hv : dual l (fun k => vsc (mulQ ν (k2 k)) (sfield E c n k)) E q
      = sumQ (fun i => M (c i) (dual l (fun k => vsc (mulQ ν (k2 k)) (E i k)) E q)) n :=
    (dual_congr l _ _ E q (fun k => vsc_sfield (fun k' => mulQ ν (k2 k')) E c n k)).trans
      (dual_sfield l (fun i k' => vsc (mulQ ν (k2 k')) (E i k')) E c q n)
  have hn : dual l (nonlin R (sfield E c n)) E q = BdLip.quadF n (bco R l E q) (fun _ => ratR.zero) c :=
    dual_quad R l E c n q
  rw [hs, hv, hn]
  show _ = A (A (sumQ (fun i => sumQ (fun j => M (N (M (mulQ halfQ h) (bco R l E q i j))) (M (c i) (c j))) n) n)
      (sumQ (fun i => M (A (dual l (E i) E q) (M (mulQ halfQ h) (dual l (fun k => vsc (mulQ ν (k2 k)) (E i k)) E q))) (c i)) n))
      (N (dual l a E q))
  rw [dd_eq, lin_eq]
  have z : BdLip.quadF n (bco R l E q) (fun _ => ratR.zero) c
      = A (sumQ (fun i => sumQ (fun j => M (bco R l E q i j) (M (c i) (c j))) n) n) ratR.zero := by
    show A _ (sumQ (fun i => M ratR.zero (c i)) n) = _
    rw [sum_zero_l c n]
  rw [z]
  lib_ring

end DualM

#print axioms DualM.vdot_neg
#print axioms DualM.vdot_m
#print axioms DualM.lsum_lin5
#print axioms DualM.dual_m
#print axioms DualM.vsc_vsc_comm
#print axioms DualM.vsc_sfield
#print axioms DualM.sum_add
#print axioms DualM.dd_eq
#print axioms DualM.lin_eq
#print axioms DualM.bM
#print axioms DualM.lM
#print axioms DualM.dual_mfield
