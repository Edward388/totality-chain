/-
  lib/ResCoprime.lean — T46 shared library: the resultant decides coprimality.
    res_unit_bezout   (any commutative ring) Res_n(f, g) invertible ⇒ a f + b g = 1 for some a, b
    res_zero_no_bez   (field) f monic, Res_n(f, g) = 0 ⇒ no a, b with a f + b g = 1
    res_ne_iff        (field) Res_n(f, g) ≠ 0 ↔ ∃ a b, a f + b g = 1
  The field direction: Res = 0 gives u f + v g = 0 with v ≠ 0, |v| = deg f (lib/ResZeroCommon); from a f + b g = 1,
  v = f (a v − u b) coefficientwise (lib/CfRing), and lib/MonicDeg forces a v − u b = 0, so v = 0.
  Identities are coefficientwise (∀ c, cf … c = cf … c).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ResBezoutCf
import lib.CfRing

namespace LibResCoprime
open DetChain LibRing LibSum LibSemi LibDet LibPoly LibSylvRes LibCfMul LibSylvScal LibResZeroCommon LibCfRing LibAdj

variable {R : Type} (K : CRing R)

/-- Coefficientwise equality. -/
def CEq (p q : List R) : Prop := ∀ T, cf K p T = cf K q T

theorem comm (p q : List R) : CEq K (mulP K p q) (mulP K q p) := LibResMulFirstAll.cf_mulP_comm K p q

/-- **Res invertible ⇒ a f + b g = 1** (any commutative ring). -/
theorem res_unit_bezout (n m : Nat) (f g : List R) (hf : f.length ≤ m + 1) (hg : g.length ≤ n + 1) (hN : 0 < n + m)
    (s : R) (hs : K.mul (det K (n + m) (sylv K n f g)) s = K.one) :
    ∃ a b : List R, CEq K (addP K (mulP K a f) (mulP K b g)) [K.one] := by
  refine ⟨mulC K s (vl (fun i => adjL K (n + m) (sylv K n f g) 0 i) n),
    mulC K s (vl (fun j => adjL K (n + m) (sylv K n f g) 0 (n + j)) m), fun T => ?_⟩
  have e := LibResBezoutCf.res_bezout_cf K n m f g hf hg hN T
  rw [cf_addP] at e
  rw [cf_addP, cf_mulP_mulC, cf_mulP_mulC]
  calc _ = K.mul s (K.add (cf K (mulP K (vl (fun i => adjL K (n + m) (sylv K n f g) 0 i) n) f) T)
              (cf K (mulP K (vl (fun j => adjL K (n + m) (sylv K n f g) 0 (n + j)) m) g) T)) := by lib_ring
    _ = K.mul s (cf K [det K (n + m) (sylv K n f g)] T) := by rw [e]
    _ = cf K [K.one] T := by
      cases T with
      | zero => show K.mul s (det K (n + m) (sylv K n f g)) = K.one; rw [← hs]; lib_ring
      | succ T => show K.mul s K.zero = K.zero; lib_ring

/-- The key computation: from u f + v g = 0 and a f + b g = 1, v = f (a v − u b) coefficientwise. -/
theorem v_mult (f g u v a b : List R) (hall : CEq K (addP K (mulP K u f) (mulP K v g)) [])
    (hab : CEq K (addP K (mulP K a f) (mulP K b g)) [K.one]) :
    CEq K v (mulP K f (addP K (mulP K a v) (mulC K (K.neg K.one) (mulP K u b)))) := by
  intro T
  have hvg : CEq K (mulP K v g) (mulC K (K.neg K.one) (mulP K u f)) := fun T => by
    have e := hall T
    rw [cf_addP] at e
    rw [cf_mulC]
    calc cf K (mulP K v g) T
        = K.add (K.add (cf K (mulP K u f) T) (cf K (mulP K v g) T)) (K.mul (K.neg K.one) (cf K (mulP K u f) T)) := by lib_ring
      _ = K.add (cf K [] T) (K.mul (K.neg K.one) (cf K (mulP K u f) T)) := by rw [e]
      _ = _ := by show K.add K.zero _ = _; lib_ring
  -- v = v · 1 = v (a f + b g)
  have h1 : cf K v T = cf K (mulP K v (addP K (mulP K a f) (mulP K b g))) T := by
    rw [← LibResMulFirstAll.cf_one_mul K v T, cf_mulP_congr K [K.one] (addP K (mulP K a f) (mulP K b g)) v v
      (fun j => (hab j).symm) (fun _ => rfl), comm]
  -- v (a f) = f (a v)
  have h2 : cf K (mulP K v (mulP K a f)) T = cf K (mulP K f (mulP K a v)) T := by
    rw [← cf_mulP_assoc, comm, cf_mulP_congr K f f (mulP K v a) (mulP K a v) (fun _ => rfl) (comm K v a)]
  -- v (b g) = (−1) · f (u b)
  have h3 : cf K (mulP K v (mulP K b g)) T = K.mul (K.neg K.one) (cf K (mulP K f (mulP K u b)) T) := by
    rw [cf_mulP_congr K v v (mulP K b g) (mulP K g b) (fun _ => rfl) (comm K b g), ← cf_mulP_assoc,
      cf_mulP_congr K (mulP K v g) (mulC K (K.neg K.one) (mulP K u f)) b b hvg (fun _ => rfl), cf_mulP_mulC,
      cf_mulP_assoc, cf_mulP_congr K u u (mulP K f b) (mulP K b f) (fun _ => rfl) (comm K f b), ← cf_mulP_assoc, comm]
  rw [h1, cf_mulP_addP_r, h2, h3, cf_mulP_addP_r, comm K f (mulC K (K.neg K.one) (mulP K u b)) T, cf_mulP_mulC,
    comm K (mulP K u b) f T]

variable [DecidableEq R] (hK : NoZD K) (h10 : K.one ≠ K.zero) (inv : R → R) (hinv : ∀ a, a ≠ K.zero → K.mul a (inv a) = K.one)

include hK h10 hinv in
/-- **Over a field, Res_n(f, g) = 0 ⇒ f, g are not Bezout-coprime.** -/
theorem res_zero_no_bez (n m' : Nat) (f g : List R) (hf : f.length = m' + 2) (hm : cf K f (m' + 1) = K.one)
    (hg : g.length ≤ n + 1) (hR : det K (n + (m' + 1)) (sylv K n f g) = K.zero) :
    ¬ ∃ a b : List R, CEq K (addP K (mulP K a f) (mulP K b g)) [K.one] := by
  intro ⟨a, b, hab⟩
  obtain ⟨u, v, _, hv, ⟨j, hj, hvj⟩, hall⟩ := res_zero_common K hK h10 inv hinv n m' f g hf hm hg hR
  have hW := v_mult K f g u v a b hall hab
  have hW0 := LibMonicDeg.monic_deg K m' 0 f _ hf hm (fun c hc => by
    rw [← hW c]; exact LibResTop.cf_ge K v c (by rw [hv]; exact hc))
  apply hvj
  rw [hW j, cf_mulP_conv, conv_ext_r K _ _ (fun _ => K.zero) (fun i => hW0 i (Nat.zero_le i)),
    LibConvAssoc.conv_comm, conv_zero_l]

include hK h10 hinv in
/-- **Over a field: Res_n(f, g) ≠ 0 ↔ a f + b g = 1 for some a, b** (f monic, n ≥ 1 or deg f ≥ 1). -/
theorem res_ne_iff (n m' : Nat) (f g : List R) (hf : f.length = m' + 2) (hm : cf K f (m' + 1) = K.one)
    (hg : g.length ≤ n + 1) :
    det K (n + (m' + 1)) (sylv K n f g) ≠ K.zero ↔ ∃ a b : List R, CEq K (addP K (mulP K a f) (mulP K b g)) [K.one] := by
  refine ⟨fun hne => ?_, fun hb hR => res_zero_no_bez K hK h10 inv hinv n m' f g hf hm hg hR hb⟩
  exact res_unit_bezout K n (m' + 1) f g (Nat.le_of_eq hf) hg (Nat.lt_of_lt_of_le (Nat.zero_lt_succ m') (Nat.le_add_left _ n))
    (inv _) (hinv _ hne)

end LibResCoprime

#print axioms LibResCoprime.comm
#print axioms LibResCoprime.res_unit_bezout
#print axioms LibResCoprime.v_mult
#print axioms LibResCoprime.res_zero_no_bez
#print axioms LibResCoprime.res_ne_iff
