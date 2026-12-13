/-
  ns/CNStepRes.lean — T37 goal NS-CN1c-8 (b) (residual steps of G795cnR from the midpoint field): for the step
  a′ = 2s − a (ns/CNZero.aNext) the Crank–Nicolson residual of stmt/NSCNR is twice the midpoint field,
  cnRes R ν h a a′ k = 2·mfield R ν h a s k, so Σ_{box R} |cnRes|² = 4 Σ_{box R} |mfield|², and a′ is an ε-step
  (Open.NS.CNStepE) as soon as 4 Σ |mfield|² ≤ ε and a, s vanish off box R. An approximate zero of the midpoint
  field (the lattice argument) is thus enough for the existence half of G795cnR.
    res_c        one coordinate: (2s − a) − a − hF = 2(s − a − (h/2)F)
    res_eq       cnRes at aNext a s is 2·mfield
    vn_sc        |2v|² = 4|v|²
    lsum_sc      Σ c f = c Σ f over a list of modes
    res_sum      Σ_{box R} |cnRes|² = 4 Σ_{box R} |mfield|²
    step_e       the statement
  Lean 4 core plus ns/CNZero, ns/FlatV, stmt/NSCNR. Proofs by hand.
-/
import ns.CNZero
import ns.FlatV
import stmt.NSCNR

namespace CNStepRes
open LibRat LibRing GalerkinQ GalerkinCN CNZero FlatV Open.NS

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- The residual identity on atoms (t = 2, q = 1/2 kept symbolic). -/
theorem res_id (t q s0 a0 F h : Q) :
    A (A (M t s0) (M (N ratR.one) a0)) (M (N ratR.one) (A a0 (M h F)))
      = A (A (M t (A (A s0 (M (N ratR.one) a0)) (M (N ratR.one) (M (M q h) F))))
        (M (M h F) (A (M t q) (N ratR.one))))
        (M (A t (N (A ratR.one ratR.one))) a0) := by
  lib_ring

theorem res_c (s0 a0 F h : Q) :
    addQ (addQ (mulQ (qI 2) s0) (mulQ (negQ oneQ) a0)) (mulQ (negQ oneQ) (addQ a0 (mulQ h F)))
      = mulQ (qI 2) (addQ (addQ s0 (mulQ (negQ oneQ) a0)) (mulQ (negQ oneQ) (mulQ (mulQ halfQ h) F))) := by
  show A (A (M (qI 2) s0) (M (N ratR.one) a0)) (M (N ratR.one) (A a0 (M h F)))
    = M (qI 2) (A (A s0 (M (N ratR.one) a0)) (M (N ratR.one) (M (M halfQ h) F)))
  rw [res_id (qI 2) halfQ s0 a0 F h, two_half, two_eq]
  lib_ring

/-- **The residual of the step 2s − a is twice the midpoint field.** -/
theorem res_eq (R : Nat) (ν h : Q) (a s : K3 → V) (k : K3) :
    cnRes R ν h a (aNext a s) k = vsc (qI 2) (mfield R ν h a s k) := by
  have hm : ∀ p, mid a (aNext a s) p = s p := mid_next a s
  show vadd (aNext a s k) (vneg (vadd (a k) (vsc h (vadd (nonlin R (mid a (aNext a s)) k)
      (vneg (vsc (mulQ ν (k2 k)) (mid a (aNext a s) k))))))) = vsc (qI 2) (mfield R ν h a s k)
  rw [nonlin_congr R _ s hm k, hm k]
  exact v_ext _ _ (res_c _ _ _ h) (res_c _ _ _ h) (res_c _ _ _ h) (res_c _ _ _ h) (res_c _ _ _ h) (res_c _ _ _ h)

theorem vn_sc (v : V) : vnorm2 (vsc (qI 2) v) = M (M (qI 2) (qI 2)) (vnorm2 v) := by
  show A (A (A (M (M (qI 2) v.x.re) (M (qI 2) v.x.re)) (M (M (qI 2) v.x.im) (M (qI 2) v.x.im)))
      (A (M (M (qI 2) v.y.re) (M (qI 2) v.y.re)) (M (M (qI 2) v.y.im) (M (qI 2) v.y.im))))
      (A (M (M (qI 2) v.z.re) (M (qI 2) v.z.re)) (M (M (qI 2) v.z.im) (M (qI 2) v.z.im)))
    = M (M (qI 2) (qI 2)) (A (A (A (M v.x.re v.x.re) (M v.x.im v.x.im)) (A (M v.y.re v.y.re) (M v.y.im v.y.im)))
      (A (M v.z.re v.z.re) (M v.z.im v.z.im)))
  generalize v.x.re = p1
  generalize v.x.im = p2
  generalize v.y.re = p3
  generalize v.y.im = p4
  generalize v.z.re = p5
  generalize v.z.im = p6
  generalize qI 2 = t
  lib_ring

theorem lsum_sc (c : Q) (f : K3 → Q) : ∀ ks : List K3, lsumK (fun k => M c (f k)) ks = M c (lsumK f ks)
  | [] => by
    show ratR.zero = M c ratR.zero
    lib_ring
  | k :: ks => by
    show A (M c (f k)) (lsumK (fun k => M c (f k)) ks) = M c (A (f k) (lsumK f ks))
    rw [lsum_sc c f ks]
    lib_ring

/-- **Σ_{box R} |cnRes|² = 4 Σ_{box R} |mfield|².** -/
theorem res_sum (R : Nat) (ν h : Q) (a s : K3 → V) :
    qsum (box R) (fun k => vnorm2 (cnRes R ν h a (aNext a s) k))
      = M (M (qI 2) (qI 2)) (qsum (box R) (fun k => vnorm2 (mfield R ν h a s k))) := by
  rw [qsum_lsum, qsum_lsum]
  have e : lsumK (fun k => vnorm2 (cnRes R ν h a (aNext a s) k)) (box R)
      = lsumK (fun k => M (M (qI 2) (qI 2)) (vnorm2 (mfield R ν h a s k))) (box R) :=
    lsum_congr _ _ (fun k => by rw [res_eq R ν h a s k, vn_sc]) (box R)
  rw [e, lsum_sc]

/-- **A small midpoint field gives an ε-step of G795cnR.** -/
theorem step_e (R : Nat) (ν h ε : Q) (a s : K3 → V) (ha : ∀ k, inBox R k = false → a k = vz)
    (hs : ∀ k, inBox R k = false → s k = vz)
    (hsmall : leQ (M (M (qI 2) (qI 2)) (qsum (box R) (fun k => vnorm2 (mfield R ν h a s k)))) ε) :
    CNStepE R ν h ε a (aNext a s) := by
  refine ⟨fun k hb => ?_, ?_⟩
  · show vadd (vsc (qI 2) (s k)) (vneg (a k)) = vz
    rw [ha k hb, hs k hb]
    exact v_ext _ _ zero_c zero_c zero_c zero_c zero_c zero_c
  · rw [res_sum]
    exact hsmall

end CNStepRes

#print axioms CNStepRes.res_id
#print axioms CNStepRes.res_c
#print axioms CNStepRes.res_eq
#print axioms CNStepRes.vn_sc
#print axioms CNStepRes.lsum_sc
#print axioms CNStepRes.res_sum
#print axioms CNStepRes.step_e
