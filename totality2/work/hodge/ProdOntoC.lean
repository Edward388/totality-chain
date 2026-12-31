/-
  hodge/ProdOntoC.lean — HODGE goal HC-T1d-2c-7c2 (the onto clause of the product triangulation, chart z0 /= 0): a
  point z = (z0, z1, z2, z3) of C^4 (Cauchy coordinates) on the quadric z2 z1 = z0 z3 (in the limit) with z0
  bounded away from 0 makes angle at most 4 (e1 + e1) with a value of the product map at a simplex of prodK.
  Steps: the octahedral onto clause (hodge/OctOntoP.oct_onto) for the two P^1 points (z0 : z2) and (z0 : z1); the
  angle of Segre points (hodge/SegAngle.seg_angle); the bridge to the product map (hodge/ProdOntoB.prod_hit); the
  scaled point z0 z differs from the Segre point of (z0, z2), (z0, z1) only in the last coordinate, which is the
  quadric value, so the angle moves to z0 z (hodge/AngNearSeq.ang_near_seq), and the scalar z0 is removed
  (hodge/AngScaleC4.ang_scale).
    sig_two    an octahedral value is a pair
    gm_comm    a b = b a in the Gaussian rationals
    ptx2       a pair of Cauchy numbers with a nonzero first entry is a point of P^1
    sq_pick    for delta > 0 some eta > 0 has eta^2 <= delta
    gn_self, gn_swap, lb_sum, ne_lb
    scale_lift the angle bound for z0 z gives the bound for z
    onto_c0    the chart z0 /= 0
  Lean 4 core plus hodge/ProdOntoB, hodge/AngNearSeq, hodge/AngScaleC4, hodge/SegAngle, hodge/OneLe.
  Proofs by hand.
-/
import hodge.ProdOntoB
import hodge.AngNearSeq
import hodge.AngScaleC4
import hodge.SegAngle
import hodge.OneLe
import hodge.LoDir1
import hodge.UpPick
import hodge.CauchyBr

namespace ProdOntoC
open Open.HodgeF LibRat Open.RQ LibRing P1Oct P1OctMap StairC StairGrp StairWt ProdOct ProdMap SegreP ProdHit

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **An octahedral value is a pair.** -/
theorem sig_two (s : Simp) (t : List Q) : sigMap s t = [hdC (sigMap s t), hdC (tlC (sigMap s t))] := by
  unfold sigMap
  cases south s <;> rfl

/-- **A pair with a nonzero Cauchy first entry is a point of P^1.** -/
theorem ptx2 (a b : CR) (ha : CauchyC a) (hb : CauchyC b) (hn : NeZeroC a) : PtX 1 [] [a, b] :=
  ⟨rfl, (fun c hc => by
    cases hc with
    | head => exact ha
    | tail _ h =>
      cases h with
      | head => exact hb
      | tail _ h2 => cases h2),
   ⟨a, List.Mem.head _, hn⟩, (fun f hf => by cases hf)⟩

/-- a b = b a in the Gaussian rationals. -/
theorem gm_comm (a b : GQ) : gmul a b = gmul b a := by
  show ((A (M a.1 b.1) (N (M a.2 b.2))), (A (M a.1 b.2) (M a.2 b.1))) = ((A (M b.1 a.1) (N (M b.2 a.2))), (A (M b.1 a.2) (M b.2 a.1)))
  have e1 : A (M a.1 b.1) (N (M a.2 b.2)) = A (M b.1 a.1) (N (M b.2 a.2)) := by lib_ring
  have e2 : A (M a.1 b.2) (M a.2 b.1) = A (M b.1 a.2) (M b.2 a.1) := by lib_ring
  rw [e1, e2]

/-- 1 > 0. -/
theorem one_pos : PosQ ratR.one := QAbs.pos_of _ LoDir1.one_nn (fun h => OneLe.one_ne_zero h)

/-- **For delta > 0 some eta > 0 has eta^2 <= delta** (eta = delta when delta <= 1, eta = 1 otherwise). -/
theorem sq_pick (δ : Q) (hδ : PosQ δ) : ∃ η, PosQ η ∧ ratPos.nn (A δ (N (M η η))) := by
  have nδ : ratPos.nn δ := CauchyBr.nn_of_posQ δ hδ
  cases rat_total (A ratR.one (N δ)) with
  | inl h =>
    exact ⟨δ, hδ, PpLip.nn_eq (show A δ (N (M δ δ)) = M δ (A ratR.one (N δ)) by lib_ring) (ratPos.nn_mul _ _ nδ h)⟩
  | inr h =>
    exact ⟨ratR.one, one_pos, PpLip.nn_eq (show A δ (N (M ratR.one ratR.one)) = N (A ratR.one (N δ)) by lib_ring) h⟩

/-- |x - x|^2 = 0. -/
theorem gn_self (x : GQ) : gnorm2 (gsub x x) = ratR.zero := by
  show A (M (A x.1 (N x.1)) (A x.1 (N x.1))) (M (A x.2 (N x.2)) (A x.2 (N x.2))) = ratR.zero
  lib_ring

/-- |u - v|^2 = |v - u|^2. -/
theorem gn_swap (u v : GQ) : gnorm2 (gsub u v) = gnorm2 (gsub v u) := by
  show A (M (A u.1 (N v.1)) (A u.1 (N v.1))) (M (A u.2 (N v.2)) (A u.2 (N v.2)))
    = A (M (A v.1 (N u.1)) (A v.1 (N u.1))) (M (A v.2 (N u.2)) (A v.2 (N u.2)))
  lib_ring

/-- The lower bound for the scaled point: a a + a b + a c + a f >= e2 e2 when a >= e2 >= 0. -/
theorem lb_sum (a b c f e2 : Q) (ha : ratPos.nn (A a (N e2))) (he : ratPos.nn e2) (na : ratPos.nn a)
    (nb : ratPos.nn b) (nc : ratPos.nn c) (nf : ratPos.nn f) :
    ratPos.nn (A (A (A (A (A ratR.zero (M a a)) (M a b)) (M a c)) (M a f)) (N (M e2 e2))) :=
  PpLip.nn_eq (show A (A (A (A (A ratR.zero (M a a)) (M a b)) (M a c)) (M a f)) (N (M e2 e2))
      = A (A (A (A (M (A a (N e2)) a) (M e2 (A a (N e2)))) (M a b)) (M a c)) (M a f) by lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ ha na)
      (ratPos.nn_mul _ _ he ha)) (ratPos.nn_mul _ _ na nb)) (ratPos.nn_mul _ _ na nc)) (ratPos.nn_mul _ _ na nf))

/-- **A number above e^2 > 0 is not zero.** -/
theorem ne_lb (x ε : Q) (pε : PosQ ε) (h : leQ (mulQ ε ε) x) : x ≠ zeroQ := fun hx => by
  have a : ratPos.nn (A x (N (M ε ε))) := QLe.nn_sub_of_le h
  rw [hx] at a
  have b : ratPos.nn (N (M ε ε)) := PpLip.nn_eq (show N (M ε ε) = A ratR.zero (N (M ε ε)) by lib_ring) a
  exact QAbs.ne_of_pos _ (UpPick.pos_mul2 _ _ pε pε) (rat_antisymm (M ε ε) (ratPos.nn_sq ε) b)

/-- **The angle bound for z0 z gives the bound for z.** -/
theorem scale_lift (z0 z1 z2 z3 p0 p1 p2 p3 : CR) (E ε : Q) (pε : PosQ ε) (N0 : Nat)
    (h0 : ∀ n, N0 ≤ n → leQ (mulQ ε ε) (gnorm2 (z0 n)))
    (h : AngleLe [pm z0 z0, pm z0 z1, pm z0 z2, pm z0 z3] [p0, p1, p2, p3] E) :
    AngleLe [z0, z1, z2, z3] [p0, p1, p2, p3] E := fun η hη => by
  obtain ⟨N2, h2⟩ := h η hη
  refine ⟨N0 + N2, fun n hn => ?_⟩
  exact AngScaleC4.ang_scale (z0 n) (z0 n) (z1 n) (z2 n) (z3 n) (p0 n) (p1 n) (p2 n) (p3 n) (addQ E η)
    (ne_lb _ ε pε (h0 n (Nat.le_trans (Nat.le_add_right N0 N2) hn)))
    (h2 n (Nat.le_trans (Nat.le_add_left N2 N0) hn))

/-- **The onto clause in the chart z0 /= 0.** -/
theorem onto_c0 (z0 z1 z2 z3 : CR) (c0 : CauchyC z0) (c1 : CauchyC z1) (c2 : CauchyC z2) (ε : Q) (pε : PosQ ε)
    (N0 : Nat) (h0 : ∀ n, N0 ≤ n → leQ (mulQ ε ε) (gnorm2 (z0 n)))
    (hq : EqC (fun n => gsub (gmul (z2 n) (z1 n)) (gmul (z0 n) (z3 n))) zeroC) (e1 : Q) (pe1 : PosQ e1) :
    ∃ (c : Simp) (u : List Q), c ∈ prodK ∧ allNN u ∧ ratPos.nn (A ratR.one (N (sumL u))) ∧
      AngleLe [z0, z1, z2, z3] (prodSig c u) (M (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (addQ e1 e1)) := by
  have nz : NeZeroC z0 := ⟨ε, pε, N0, h0⟩
  obtain ⟨s1, t1, hs1, ht1, ha1⟩ := OctOntoP.oct_onto [z0, z2] (ptx2 z0 z2 c0 c2 nz) e1 pe1
  obtain ⟨s2, t2, hs2, ht2, ha2⟩ := OctOntoP.oct_onto [z0, z1] (ptx2 z0 z1 c0 c1 nz) e1 pe1
  have hb1 : AngleLe [z0, z2] [hdC (sigMap s1 t1), hdC (tlC (sigMap s1 t1))] e1 := by
    rw [← sig_two s1 t1]
    exact ha1
  have hb2 : AngleLe [z0, z1] [hdC (sigMap s2 t2), hdC (tlC (sigMap s2 t2))] e1 := by
    rw [← sig_two s2 t2]
    exact ha2
  have ne1 : ratPos.nn e1 := CauchyBr.nn_of_posQ e1 pe1
  have hs := SegAngle.seg_angle z0 z2 z0 z1 _ _ _ _ e1 e1 ne1 ne1 hb1 hb2
  obtain ⟨c, u, hc, _, hnn, hsum, heq⟩ := ProdOntoB.prod_hit s1 s2 t1 t2 hs1 hs2 ht1 ht2
  refine ⟨c, u, hc, hnn, hsum, ?_⟩
  rw [heq]
  have pc : PosQ (M (M ε ε) (M ε ε)) := UpPick.pos_mul2 _ _ (UpPick.pos_mul2 _ _ pε pε) (UpPick.pos_mul2 _ _ pε pε)
  have hz : ∀ n, N0 ≤ n → ratPos.nn (A (A (A (A (A ratR.zero (gnorm2 (pm z0 z0 n))) (gnorm2 (pm z0 z1 n)))
      (gnorm2 (pm z0 z2 n))) (gnorm2 (pm z0 z3 n))) (N (M (M ε ε) (M ε ε)))) := fun n hn => by
    show ratPos.nn (A (A (A (A (A ratR.zero (gnorm2 (gmul (z0 n) (z0 n)))) (gnorm2 (gmul (z0 n) (z1 n))))
      (gnorm2 (gmul (z0 n) (z2 n)))) (gnorm2 (gmul (z0 n) (z3 n)))) (N (M (M ε ε) (M ε ε))))
    rw [SegreP.gnorm2_mul, SegreP.gnorm2_mul, SegreP.gnorm2_mul, SegreP.gnorm2_mul]
    exact lb_sum _ _ _ _ _ (QLe.nn_sub_of_le (h0 n hn)) (ratPos.nn_sq ε)
      (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)) (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _))
      (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)) (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _))
  have hd : ∀ δ, PosQ δ → ∃ Nd, ∀ n, Nd ≤ n → ratPos.nn (A δ (N (A (A (A (A ratR.zero
      (gnorm2 (gsub (pm z0 z0 n) (pm z0 z0 n)))) (gnorm2 (gsub (pm z0 z1 n) (pm z0 z1 n))))
      (gnorm2 (gsub (pm z0 z2 n) (pm z2 z0 n)))) (gnorm2 (gsub (pm z0 z3 n) (pm z2 z1 n)))))) := fun δ hδ => by
    obtain ⟨η, hη, hηδ⟩ := sq_pick δ hδ
    obtain ⟨N1, h1⟩ := hq η hη
    refine ⟨N1, fun n hn => ?_⟩
    have hdd : ratPos.nn (A (M (A ratR.zero η) (A ratR.zero η))
        (N (gnorm2 (gsub (gsub (gmul (z2 n) (z1 n)) (gmul (z0 n) (z3 n))) gzero)))) :=
      QLe.nn_sub_of_le (h1 n hn)
    rw [SegInv0.gn_sub0] at hdd
    show ratPos.nn (A δ (N (A (A (A (A ratR.zero
      (gnorm2 (gsub (gmul (z0 n) (z0 n)) (gmul (z0 n) (z0 n))))) (gnorm2 (gsub (gmul (z0 n) (z1 n)) (gmul (z0 n) (z1 n)))))
      (gnorm2 (gsub (gmul (z0 n) (z2 n)) (gmul (z2 n) (z0 n))))) (gnorm2 (gsub (gmul (z0 n) (z3 n)) (gmul (z2 n) (z1 n)))))))
    rw [gn_self (gmul (z0 n) (z0 n)), gn_self (gmul (z0 n) (z1 n)), gm_comm (z0 n) (z2 n),
      gn_self (gmul (z2 n) (z0 n)), gn_swap (gmul (z0 n) (z3 n)) (gmul (z2 n) (z1 n))]
    generalize gnorm2 (gsub (gmul (z2 n) (z1 n)) (gmul (z0 n) (z3 n))) = X at hdd ⊢
    exact PpLip.nn_eq (show A δ (N (A (A (A (A ratR.zero ratR.zero) ratR.zero) ratR.zero) X))
        = A (A δ (N (M η η))) (A (M (A ratR.zero η) (A ratR.zero η)) (N X)) by lib_ring)
      (ratPos.nn_add _ _ hηδ hdd)
  exact scale_lift z0 z1 z2 z3 _ _ _ _ _ ε pε N0 h0
    (AngNearSeq.ang_near_seq _ _ _ _ _ _ _ _ _ _ _ _ (addQ e1 e1) (M (M ε ε) (M ε ε))
      (ratPos.nn_add _ _ ne1 ne1) pc N0 hz hd hs)

end ProdOntoC

#print axioms ProdOntoC.sig_two
#print axioms ProdOntoC.gm_comm
#print axioms ProdOntoC.one_pos
#print axioms ProdOntoC.ptx2
#print axioms ProdOntoC.sq_pick
#print axioms ProdOntoC.gn_self
#print axioms ProdOntoC.gn_swap
#print axioms ProdOntoC.lb_sum
#print axioms ProdOntoC.ne_lb
#print axioms ProdOntoC.scale_lift
#print axioms ProdOntoC.onto_c0
