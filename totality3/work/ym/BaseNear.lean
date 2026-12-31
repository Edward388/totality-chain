/-
  ym/BaseNear — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d5, part 4): the plaquettes of the base
  configuration B(x) are near 1 wherever the energy is small and the small coordinates are small.
    base      P₀ − 1 = (P − 1) − (W − 1) P₀, so |P − 1| ≤ r and |g_l − 1| ≤ b give |P₀ − 1| ≤ r + 4 b
    mem_le    one plaquette has at most the energy of the list
    near_p    **if 2 E(emb z) ≤ r² and y is in the small set, every plaquette of B(x) is at distance at most r + 28 η from 1**
    qu_up, qu_lo   **ChartQuad.act_up and act_lo without a hypothesis on the holonomies: small energy is enough**
  So on the support of the cut-off the energy is the quadratic form F(x, y) up to the factor 1 + s and an error of fourth order in η and r.
  F still depends on x.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.ChartQuad

namespace BaseNear

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open TwistGap (H4 qn qm qc)
open SheetSum (qo qa qg)
open SliceGp (Cf Un vl vl_un)
open SU2Char (cN)
open FlatStep (pl mv)
open CurlMove (m1 plq wa hh)
open PlaqMove (Nb)
open KerChart (emb)
open GridUn (Al)
open GaussSum (sm)
open PlaqBack (rd er)
open ChartQuad (sz sz_nn Bs yy bs_un yy_sm back pl_cg E2 Fx)

section
open YMChain QBinom UVRec
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem idp (w p : H4 R) : qa K (m1 K (qm K w p)) (qg K (qm K (m1 K w) p)) = m1 K p := by
  apply SheetSum.h4_ext <;>
  · cases w with | mk w0 v =>
    cases v
    cases p with | mk p0 u =>
    cases u
    simp only [m1, SheetSum.qa, SheetSum.qg, SheetSum.qo, TwistGap.qm, TwistGap.dot, TwistGap.cr, TwistGap.sc, TwistGap.ad, TwistGap.ng]
    lib_ring

theorem nb_qg (x : H4 R) (a : R) (h : Nb K O x a) : Nb K O (qg K x) a := by
  refine ⟨h.1, ?_⟩
  have e : qn K (qg K x) = qn K x := by
    cases x with | mk x0 v =>
    cases v
    dsimp only [qn, SheetSum.qg, TwistGap.nr, TwistGap.dot, TwistGap.ng]
    lib_ring
  rw [e]
  exact h.2

variable {A : Type} (rt : PathShift.Rt K O) (h1 : O.le K.zero K.one) (b r : R) (b0 : O.le K.zero b) (x g : A → H4 R) (ux : ∀ l, qn K (x l) = K.one) (hg : ∀ l, CurlMove.Sm K O b (g l))

include rt h1 b0 ux hg in
/-- **the plaquette before the displacement** -/
theorem base (q : A × A × A × A) (h : Nb K O (m1 K (plq K (mv K x g) q)) r) : Nb K O (m1 K (plq K x q)) (K.add r (K.mul (K.mul (cN K 4) b) K.one)) := by
  have n1 := (CurlMove.first K O rt h1 b b0 (hh K x g q) (PlaqQuad.hh_sm K O b x g ux hg q)).1
  have u := PlaqBack.plq_un K x ux q
  have t := PlaqMove.nb_add K O rt _ _ _ _ h (nb_qg K O _ _ (PlaqMove.nb_mul K O _ _ _ _ n1 (PlaqMove.nb_one K O h1 _ u)))
  rw [← CurlMove.wa_hh K x g ux q, idp] at t
  exact t
end

/-- one term of a sum of nonnegative terms -/
theorem mem_le {A : Type} (f : A → Q) (h : ∀ a, ratO.le ratR.zero (f a)) : ∀ (P : List A) (a : A), a ∈ P → ratO.le (f a) (sm ratR f P)
  | _ :: P, _, List.Mem.head _ => of_cert ratR ratO _ _ _ (GaussSum.sm_nn ratR ratO f P (fun a _ => h a)) (by
    show ratR.add (ratR.add _ (sm ratR f P)) (ratR.neg _) = _
    lib_ring)
  | b :: P, a, List.Mem.tail _ m => ratO.le_trans _ _ _ (mem_le f h P a m) (of_cert ratR ratO _ _ _ (h b) (by
    show ratR.add (ratR.add (f b) (sm ratR f P)) (ratR.neg (sm ratR f P)) = _
    generalize sm ratR f P = s
    lib_ring))

section
variable (q m : Nat) (P : List (Nat × Nat × Nat × Nat)) (η : Q) (η0 : ratO.le ratR.zero η) (z : Cf ratR 3 × Cf ratR (m + m)) (a : Al η (m + m) z.2)
  (r : Q) (r0 : ratO.le ratR.zero r) (hE : ratO.le (E2 q m P z) (ratR.mul r r))

/-- the bound of the base plaquettes -/
def pp (r η : Q) : Q := ratR.add r (ratR.mul (ratR.mul (cN ratR 4) (sz η)) ratR.one)

include η0 a r0 hE in
/-- **the base plaquettes are near 1** -/
theorem near_p (t : Nat × Nat × Nat × Nat) (ht : t ∈ P) : Nb ratR ratO (m1 ratR (plq ratR (Bs q m z.1) t)) (pp r η) := by
  have ug := PlaqBack.left_sm ratR ratO (sz η) _ _ (bs_un q m z.1) (yy_sm q m η η0 z a)
  have um : ∀ l, qn ratR (mv ratR (Bs q m z.1) (rd ratR (Bs q m z.1) (yy q m z)) l) = ratR.one := fun l => by
    rw [back q m z l]
    exact vl_un ratR _ _ _
  refine base ratR ratO PolyLoss.rtQ one_nn (sz η) r (sz_nn η η0) (Bs q m z.1) (rd ratR (Bs q m z.1) (yy q m z)) (bs_un q m z.1) ug t ⟨r0, ?_⟩
  have e : ∀ t, PlaqQuad.dfp ratR (Bs q m z.1) (rd ratR (Bs q m z.1) (yy q m z)) t = qn ratR (m1 ratR (plq ratR (mv ratR (Bs q m z.1) (rd ratR (Bs q m z.1) (yy q m z))) t)) :=
    fun t => (CurlMove.qn_m1 ratR _ (PlaqBack.plq_un ratR _ um t)).symm
  rw [← e t]
  refine ratO.le_trans _ _ _ (mem_le _ (fun t => ?_) P t ht) (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (ChartQuad.en q m P z)) hE)
  rw [e t]
  exact PlaqQuad.qn0 ratR ratO _

variable (s : Q) (s0 : ratO.le ratR.zero s)

include η0 a r0 hE s0 in
/-- **the energy from above by the form** -/
theorem qu_up : ratO.le (ratR.mul s (E2 q m P z)) (ratR.add (ratR.mul (ratR.add s (ratR.mul s s)) (Fx q m P z)) (ratR.mul (cN ratR P.length) (er ratR s (sz η) (pp r η)))) :=
  ChartQuad.act_up q m P η η0 z a s s0 (pp r η) (near_p q m P η η0 z a r r0 hE)

include η0 a r0 hE s0 in
/-- **the energy from below by the form** -/
theorem qu_lo : ratO.le (ratR.mul s (Fx q m P z)) (ratR.add (ratR.mul (ratR.add s (ratR.mul s s)) (E2 q m P z)) (ratR.mul (cN ratR P.length) (er ratR s (sz η) (pp r η)))) :=
  ChartQuad.act_lo q m P η η0 z a s s0 (pp r η) (near_p q m P η η0 z a r r0 hE)
end

end BaseNear
#print axioms BaseNear.idp
#print axioms BaseNear.nb_qg
#print axioms BaseNear.base
#print axioms BaseNear.mem_le
#print axioms BaseNear.near_p
#print axioms BaseNear.qu_up
#print axioms BaseNear.qu_lo
