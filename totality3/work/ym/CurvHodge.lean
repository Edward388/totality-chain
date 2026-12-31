/-
  ym/CurvHodge — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l12b): the curl and the divergence on a lattice with curvature.
  ym/OpHodge needs commuting shifts U_i.  Here U_i U_j = P_ij U_j U_i with maps P_ij which keep the length; for the covariant shifts of a configuration P_ij is the rotation by the plaquette.
  d_i = U_i − 1, G_ij = 1 − P_ij, a_ij = U_i A_j + A_i, b_ij = U_j A_i + A_j, and cc_ij = a_ij − P_ij b_ij is the covariant curl of ym/CurlOp.
    mixc     ⟨d_i a, d_j b⟩ = ⟨d_j' a, d_i' b⟩ − kp_ij(a, b), kp_ij(a, b) = ⟨G_ij U_j U_i R_j a, U_j b⟩
    cc_e     |cc_ij|² = |d_i A_j − d_j A_i|² + 2 ⟨a_ij, G_ij b_ij⟩
    hodgec   **Σ|cc_ij|² + 2 |δA|² = 2 Σ|d_i A_j|² + 2 Σ ⟨a_ij, G_ij b_ij⟩ + 2 Σ kp_ij(A_j, A_i)**; every new term has one factor 1 − P_ij
    low      **if − 2 ⟨f, G_ij g⟩ ≤ ε (|f|² + |g|²) for all i, j, then 2 Σ|d_i A_j|² ≤ Σ|cc_ij|² + 2 |δA|² + 5 ε Σ (|A_i|² + |A_j|²)**
  So up to the curvature the operator of the curl with the gauge fixing term is a covariant Laplacian, the operator of ym/DiaMag.  That the shifts of a configuration have these properties is
  not shown here, and nothing is said about configurations with large plaquettes.  BandPlaq.PlaqB, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.OpHodge
import ym.CurlOp

namespace CurvHodge

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open OrthSys OpHodge UVRec CellLoss
open PivFun (su)
open ModeSum (su_ext su_add su_mul su_swap su_zero)

theorem su_nn : ∀ (n : Nat) (f : Nat → Q), (∀ i, ratO.le ratR.zero (f i)) → ratO.le ratR.zero (su n f)
  | 0, _, _ => ratO.le_refl _
  | n + 1, f, h => nn_add ratR ratO _ _ (h n) (su_nn n f h)

section
variable {X : Type} {s : (X → Q) → Q} (hs : Sm s)

include hs in
theorem s_sub (p q : X → Q) : s (fun x => ratR.add (p x) (ratR.neg (q x))) = ratR.add (s p) (ratR.neg (s q)) := by
  rw [hs.ex _ (fun x => ratR.add (p x) (ratR.mul (ratR.neg ratR.one) (q x))) (fun x => by lib_ring), hs.ad, hs.ml]
  lib_ring

include hs in
theorem s_cm (p q : X → Q) : s (fun x => ratR.mul (p x) (q x)) = s (fun x => ratR.mul (q x) (p x)) := hs.ex _ _ (fun _ => ratR.mul_comm _ _)

include hs in
/-- the product of two differences -/
theorem s_ex (p q a b : X → Q) : s (fun x => ratR.mul (ratR.add (p x) (ratR.neg (a x))) (ratR.add (q x) (ratR.neg (b x)))) =
    ratR.add (ratR.add (s (fun x => ratR.mul (p x) (q x))) (s (fun x => ratR.mul (a x) (b x)))) (ratR.neg (ratR.add (s (fun x => ratR.mul (p x) (b x))) (s (fun x => ratR.mul (a x) (q x))))) := by
  rw [← hs.ad, ← hs.ad, ← s_sub hs]
  exact hs.ex _ _ (fun x => by lib_ring)

include hs in
theorem ob_mv {T R : (X → Q) → X → Q} (o : Ob s s T R ratR.one) (f g : X → Q) : s (fun x => ratR.mul (T f x) (g x)) = s (fun x => ratR.mul (f x) (R g x)) := by
  rw [o.dl f g, ratR.one_mul]

include hs in
/-- products are kept -/
theorem ob_ip {T R : (X → Q) → X → Q} (o : Ob s s T R ratR.one) (f g : X → Q) : s (fun x => ratR.mul (T f x) (T g x)) = s (fun x => ratR.mul (f x) (g x)) := by
  rw [ob_mv hs o f (T g)]
  exact hs.ex _ _ (fun x => by rw [o.rt g x])

variable (U R : Nat → (X → Q) → X → Q) (o : ∀ i, Ob s s (U i) (R i) ratR.one) (P P' : Nat → Nat → (X → Q) → X → Q) (hP : ∀ i j, Ob s s (P i j) (P' i j) ratR.one)
  (rel : ∀ i j f x, U i (U j f) x = P i j (U j (U i f)) x)

/-- 1 − P -/
def Gc (i j : Nat) (f : X → Q) (x : X) : Q := ratR.add (f x) (ratR.neg (P i j f x))
/-- the term of the commutator -/
def kp (i j : Nat) (a b : X → Q) : Q := s (fun x => ratR.mul (Gc P i j (U j (U i (R j a))) x) (U j b x))

include hs o hP rel in
theorem key (i j : Nat) (a b : X → Q) : s (fun x => ratR.mul (U i a x) (U j b x)) = ratR.add (s (fun x => ratR.mul (R j a x) (R i b x))) (ratR.neg (kp (s := s) U R P i j a b)) := by
  have e1 : s (fun x => ratR.mul (U j (U i (R j a)) x) (U j b x)) = s (fun x => ratR.mul (R j a x) (R i b x)) := by
    rw [ob_ip hs (o j), ob_mv hs (o i)]
  have e2 : s (fun x => ratR.mul (P i j (U j (U i (R j a))) x) (U j b x)) = s (fun x => ratR.mul (U i a x) (U j b x)) := by
    refine hs.ex _ _ (fun x => ?_)
    rw [← rel i j (R j a) x, (o i).lT.ex _ _ (fun y => (o j).tr a y) x]
  have e3 : kp (s := s) U R P i j a b = ratR.add (s (fun x => ratR.mul (U j (U i (R j a)) x) (U j b x))) (ratR.neg (s (fun x => ratR.mul (P i j (U j (U i (R j a))) x) (U j b x)))) := by
    rw [← s_sub hs]
    unfold kp Gc
    exact hs.ex _ _ (fun x => by lib_ring)
  rw [e3, e1, e2]
  lib_ring

include hs o hP rel in
/-- **the mixed products** -/
theorem mixc (i j : Nat) (a b : X → Q) : s (fun x => ratR.mul (df U i a x) (df U j b x)) = ratR.add (s (fun x => ratR.mul (db R j a x) (db R i b x))) (ratR.neg (kp (s := s) U R P i j a b)) := by
  have l := s_ex hs (U i a) (U j b) a b
  have r := s_ex hs (R j a) (R i b) a b
  have k1 : s (fun x => ratR.mul (a x) (U j b x)) = s (fun x => ratR.mul (R j a x) (b x)) := by
    rw [s_cm hs a (U j b), ob_mv hs (o j) b a, s_cm hs b (R j a)]
  have k2 := ob_mv hs (o i) a b
  have l' : s (fun x => ratR.mul (df U i a x) (df U j b x)) = _ := l
  have r' : s (fun x => ratR.mul (db R j a x) (db R i b x)) = _ := r
  rw [l', r', key hs U R o P P' hP rel i j a b, k1, k2]
  generalize s (fun x => ratR.mul (R j a x) (R i b x)) = z1
  generalize s (fun x => ratR.mul (a x) (b x)) = z2
  generalize s (fun x => ratR.mul (a x) (R i b x)) = z3
  generalize s (fun x => ratR.mul (R j a x) (b x)) = z4
  generalize kp (s := s) U R P i j a b = z5
  lib_ring

variable (A : Nat → X → Q)

def aa (i j : Nat) (x : X) : Q := ratR.add (U i (A j) x) (A i x)
/-- **the covariant curl** -/
def cc (i j : Nat) (x : X) : Q := ratR.add (aa U A i j x) (ratR.neg (P i j (aa U A j i) x))
/-- the curvature term of the curl -/
def kc (i j : Nat) : Q := s (fun x => ratR.mul (aa U A i j x) (Gc P i j (aa U A j i) x))

include hs hP in
theorem cc_e (i j : Nat) : nm (s := s) (cc U P A i j) = ratR.add (nm (s := s) (cu U A i j)) (ratR.mul t2 (kc (s := s) U P A i j)) := by
  have l := s_ex hs (aa U A i j) (aa U A i j) (P i j (aa U A j i)) (P i j (aa U A j i))
  have r := s_ex hs (aa U A i j) (aa U A i j) (aa U A j i) (aa U A j i)
  have l' : nm (s := s) (cc U P A i j) = _ := l
  have r' : nm (s := s) (cu U A i j) = _ := (hs.ex _ _ (fun x => by
    unfold cu df aa
    lib_ring)).trans r
  have c : kc (s := s) U P A i j = ratR.add (s (fun x => ratR.mul (aa U A i j x) (aa U A j i x))) (ratR.neg (s (fun x => ratR.mul (aa U A i j x) (P i j (aa U A j i) x)))) := by
    rw [← s_sub hs]
    unfold kc Gc
    exact hs.ex _ _ (fun x => by lib_ring)
  rw [l', r', c, ob_ip hs (hP i j), s_cm hs (P i j (aa U A j i)) (aa U A i j), s_cm hs (aa U A j i) (aa U A i j)]
  generalize s (fun x => ratR.mul (aa U A i j x) (aa U A i j x)) = z1
  generalize s (fun x => ratR.mul (aa U A j i x) (aa U A j i x)) = z2
  generalize s (fun x => ratR.mul (aa U A i j x) (P i j (aa U A j i) x)) = z3
  generalize s (fun x => ratR.mul (aa U A i j x) (aa U A j i x)) = z4
  unfold t2
  lib_ring

variable (n : Nat)

/-- a double sum -/
def ss (f : Nat → Nat → Q) : Q := su n (fun i => su n (fun j => f i j))

theorem ss_ad (f g : Nat → Nat → Q) : ss n (fun i j => ratR.add (f i j) (g i j)) = ratR.add (ss n f) (ss n g) := by
  unfold ss
  rw [← su_add]
  exact su_ext n _ _ (fun i _ => su_add _ _ _)
theorem ss_ml (c : Q) (f : Nat → Nat → Q) : ss n (fun i j => ratR.mul c (f i j)) = ratR.mul c (ss n f) := by
  unfold ss
  rw [← su_mul]
  exact su_ext n _ _ (fun i _ => su_mul _ _ _)
theorem ss_cg (f g : Nat → Nat → Q) (h : ∀ i j, f i j = g i j) : ss n f = ss n g := su_ext n _ _ (fun i _ => su_ext n _ _ (fun j _ => h i j))

include hs o hP rel in
/-- **the identity with curvature** -/
theorem hodgec : ratR.add (ss n (fun i j => nm (s := s) (cc U P A i j))) (ratR.mul t2 (nm (s := s) (dv R n A))) =
    ratR.add (ratR.mul t2 (ss n (fun i j => nm (s := s) (df U i (A j))))) (ratR.mul t2 (ss n (fun i j => ratR.add (kc (s := s) U P A i j) (kp (s := s) U R P i j (A j) (A i))))) := by
  have c : ∀ i j, nm (s := s) (cc U P A i j) = ratR.add (ratR.add (nm (s := s) (df U i (A j))) (nm (s := s) (df U j (A i))))
      (ratR.add (ratR.mul (ratR.neg t2) (s (fun x => ratR.mul (db R i (A i) x) (db R j (A j) x)))) (ratR.mul t2 (ratR.add (kc (s := s) U P A i j) (kp (s := s) U R P i j (A j) (A i))))) := fun i j => by
    have r := s_ex hs (df U i (A j)) (df U i (A j)) (df U j (A i)) (df U j (A i))
    have r' : nm (s := s) (cu U A i j) = _ := r
    have w1 : s (fun x => ratR.mul (df U i (A j) x) (df U i (A j) x)) = nm (s := s) (df U i (A j)) := rfl
    have w2 : s (fun x => ratR.mul (df U j (A i) x) (df U j (A i) x)) = nm (s := s) (df U j (A i)) := rfl
    rw [cc_e hs U P P' hP A i j, r', s_cm hs (df U j (A i)) (df U i (A j)), mixc hs U R o P P' hP rel i j (A j) (A i), s_cm hs (db R j (A j)) (db R i (A i)), w1, w2]
    generalize nm (s := s) (df U i (A j)) = z1
    generalize nm (s := s) (df U j (A i)) = z2
    generalize s (fun x => ratR.mul (db R i (A i) x) (db R j (A j) x)) = z3
    generalize kc (s := s) U P A i j = z4
    generalize kp (s := s) U R P i j (A j) (A i) = z5
    unfold t2
    lib_ring
  have w : ss n (fun i j => nm (s := s) (df U j (A i))) = ss n (fun i j => nm (s := s) (df U i (A j))) := su_swap _ _ _
  have d : nm (s := s) (dv R n A) = ss n (fun i j => s (fun x => ratR.mul (db R i (A i) x) (db R j (A j) x))) := nm_su hs n (fun i x => db R i (A i) x)
  rw [ss_cg n _ _ c, ss_ad, ss_ad, ss_ad, ss_ml, ss_ml, w, d]
  generalize ss n (fun i j => nm (s := s) (df U i (A j))) = z1
  generalize ss n (fun i j => s (fun x => ratR.mul (db R i (A i) x) (db R j (A j) x))) = z2
  generalize ss n (fun i j => ratR.add (kc (s := s) U P A i j) (kp (s := s) U R P i j (A j) (A i))) = z3
  unfold t2
  lib_ring

/-! ## small curvature -/

/-- **the curvature is at most ε** -/
def Cv (ε : Q) : Prop := ∀ i j (f g : X → Q), ratO.le ratR.zero (ratR.add (ratR.mul ε (ratR.add (nm (s := s) f) (nm (s := s) g))) (ratR.mul t2 (s (fun x => ratR.mul (f x) (Gc P i j g x)))))

/-- 5 -/
def t5 : Q := ratR.add (ratR.mul t2 t2) ratR.one

variable (hp : ∀ f : X → Q, (∀ x, ratO.le ratR.zero (f x)) → ratO.le ratR.zero (s f)) (ε : Q) (e0 : ratO.le ratR.zero ε) (hc : Cv (s := s) P ε)

include hs o hp in
/-- |U_i f + g|² ≤ 2 |f|² + 2 |g|² -/
theorem aa_b (i j : Nat) : ratO.le ratR.zero (ratR.add (ratR.mul t2 (ratR.add (nm (s := s) (A j)) (nm (s := s) (A i)))) (ratR.neg (nm (s := s) (aa U A i j)))) := by
  have q := hp (fun x => ratR.mul (ratR.add (U i (A j) x) (ratR.neg (A i x))) (ratR.add (U i (A j) x) (ratR.neg (A i x)))) (fun x => SphPos.sq0 _)
  have e : s (fun x => ratR.mul (ratR.add (U i (A j) x) (ratR.neg (A i x))) (ratR.add (U i (A j) x) (ratR.neg (A i x)))) =
      ratR.add (ratR.mul t2 (ratR.add (nm (s := s) (A j)) (nm (s := s) (A i)))) (ratR.neg (nm (s := s) (aa U A i j))) := by
    have k : nm (s := s) (A j) = s (fun x => ratR.mul (U i (A j) x) (U i (A j) x)) := (ob_ip hs (o i) (A j) (A j)).symm
    rw [k]
    unfold nm
    rw [← hs.ad, ← hs.ml, ← s_sub hs]
    refine hs.ex _ _ (fun x => ?_)
    unfold aa t2
    lib_ring
  rw [e] at q
  exact q

include hs o hP rel hp e0 hc in
/-- **the Laplacian from the curl and the divergence** -/
theorem low : ratO.le (ratR.mul t2 (ss n (fun i j => nm (s := s) (df U i (A j)))))
    (ratR.add (ratR.add (ss n (fun i j => nm (s := s) (cc U P A i j))) (ratR.mul t2 (nm (s := s) (dv R n A)))) (ratR.mul (ratR.mul t5 ε) (ss n (fun i j => ratR.add (nm (s := s) (A i)) (nm (s := s) (A j)))))) := by
  have t : ∀ i j, ratO.le ratR.zero (ratR.add (ratR.mul t2 (ratR.add (kc (s := s) U P A i j) (kp (s := s) U R P i j (A j) (A i)))) (ratR.mul (ratR.mul t5 ε) (ratR.add (nm (s := s) (A i)) (nm (s := s) (A j))))) := fun i j => by
    have h1 := hc i j (aa U A i j) (aa U A j i)
    have h2 := hc i j (U j (A i)) (U j (U i (R j (A j))))
    have n1 : nm (s := s) (U j (A i)) = nm (s := s) (A i) := ob_ip hs (o j) (A i) (A i)
    have n2 : nm (s := s) (U j (U i (R j (A j)))) = nm (s := s) (A j) := by
      have m1 : nm (s := s) (U j (U i (R j (A j)))) = nm (s := s) (U i (R j (A j))) := ob_ip hs (o j) _ _
      have m2 : nm (s := s) (U i (R j (A j))) = nm (s := s) (R j (A j)) := ob_ip hs (o i) _ _
      have m3 : nm (s := s) (U j (R j (A j))) = nm (s := s) (R j (A j)) := ob_ip hs (o j) _ _
      have m4 : nm (s := s) (U j (R j (A j))) = nm (s := s) (A j) := hs.ex _ _ (fun x => by rw [(o j).tr (A j) x])
      rw [m1, m2, ← m3, m4]
    have n3 : s (fun x => ratR.mul (U j (A i) x) (Gc P i j (U j (U i (R j (A j)))) x)) = kp (s := s) U R P i j (A j) (A i) := s_cm hs _ _
    have n4 : s (fun x => ratR.mul (aa U A i j x) (Gc P i j (aa U A j i) x)) = kc (s := s) U P A i j := rfl
    rw [n1, n2, n3] at h2
    rw [n4] at h1
    have b1 := ratO.mul_nonneg _ _ e0 (aa_b hs U R o A hp i j)
    have b2 := ratO.mul_nonneg _ _ e0 (aa_b hs U R o A hp j i)
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ h1 h2) (nn_add ratR ratO _ _ b1 b2)) ?_
    generalize nm (s := s) (aa U A i j) = z1
    generalize nm (s := s) (aa U A j i) = z2
    generalize nm (s := s) (A i) = z3
    generalize nm (s := s) (A j) = z4
    generalize kc (s := s) U P A i j = z5
    generalize kp (s := s) U R P i j (A j) (A i) = z6
    unfold t5 t2
    lib_ring
  have q : ratO.le ratR.zero (ss n (fun i j => ratR.add (ratR.mul t2 (ratR.add (kc (s := s) U P A i j) (kp (s := s) U R P i j (A j) (A i)))) (ratR.mul (ratR.mul t5 ε) (ratR.add (nm (s := s) (A i)) (nm (s := s) (A j)))))) :=
    su_nn n _ (fun i => su_nn n _ (fun j => t i j))
  rw [ss_ad, ss_ml, ss_ml] at q
  rw [hodgec hs U R o P P' hP rel A n]
  refine of_cert ratR ratO _ _ _ q ?_
  generalize ss n (fun i j => nm (s := s) (df U i (A j))) = z1
  generalize ss n (fun i j => ratR.add (kc (s := s) U P A i j) (kp (s := s) U R P i j (A j) (A i))) = z2
  generalize ss n (fun i j => ratR.add (nm (s := s) (A i)) (nm (s := s) (A j))) = z3
  lib_ring
end

end CurvHodge
#print axioms CurvHodge.su_nn
#print axioms CurvHodge.s_sub
#print axioms CurvHodge.s_cm
#print axioms CurvHodge.s_ex
#print axioms CurvHodge.ob_mv
#print axioms CurvHodge.ob_ip
#print axioms CurvHodge.key
#print axioms CurvHodge.mixc
#print axioms CurvHodge.cc_e
#print axioms CurvHodge.ss_ad
#print axioms CurvHodge.ss_ml
#print axioms CurvHodge.ss_cg
#print axioms CurvHodge.hodgec
#print axioms CurvHodge.aa_b
#print axioms CurvHodge.low
