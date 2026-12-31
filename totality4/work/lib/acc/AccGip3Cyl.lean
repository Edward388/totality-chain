/-
  lib/acc/AccGip3Cyl.lean — T46 shared library, P vs NP cell 5' (round 1586, route F1 step 8d). The three-player
  discrepancy bound for the masked inner product (Babai–Nisan–Szegedy, three players), over any commutative ring with a
  positive cone. For A(u,v), B(v,z), C(u,z) with A^2, B^2, C^2 <= 1 and
    X = sum_z sum_u C(u,z) sum_v A(u,v) B(v,z) (-1)^GIP(z,u,v)        (all sums over {0,1}^n),
  2 * X^4 <= 2 * 2^(10 n) * 3^n                                                                            (gip3_cyl)
  so (X / 2^(3n))^4 <= (3/4)^n: a cylinder intersection with values in [-1,1] has correlation at most (3/4)^(n/4)
  with the three-player generalized inner product. Proof: cyl_step and regroup (first cylinder), two plain
  Cauchy–Schwarz steps over the pairs (v,w) (cs1), lindseyM for each pair with mask v xor w and ipM_swap23,
  pair_le, then xorV_shift and fw_sum; sq_mono squares the first inequality.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGip3Pair
namespace LibAccGip3Cyl
set_option autoImplicit false
open DetChain LibRing LibCS LibAccDiscStep LibAccDiscCS
open LibAccGipBias (sgn allV tk cnt_allV)
open LibAccXorShift (xorV xorV_shift)
open LibAccIpOrth (lenN)
open LibAccSumDelta (sL_add)
open LibAccLindsey (len_congr len_xor cnt_sL)
open LibAccLindseyRect (sL_le tk_nn)
open LibAccDiscIter (le_trans' mul_le)
open LibAccIp3Orth (ipM)
open LibAccLindseyM (mI lindseyM)
open LibAccMaskCount (fw th fw_sum)
open LibAccGip3Sum (len_le fw_nn)
open LibAccCylStep (cyl_step)
open LibAccCylRegroup (Hc regroup)
open LibAccGip3Pair (ipM_swap23 pair_le)

variable {R : Type} (K : CRing R)

/-- a product of two [-1,1] values is in [-1,1]. -/
theorem prod_sq (P : Pos K) (a b : R) (ha : P.nn (sub K K.one (K.mul a a))) (hb : P.nn (sub K K.one (K.mul b b))) :
    P.nn (sub K K.one (K.mul (K.mul a b) (K.mul a b))) := by
  have e : sub K K.one (K.mul (K.mul a b) (K.mul a b))
      = K.add (sub K K.one (K.mul a a)) (K.mul (K.mul a a) (sub K K.one (K.mul b b))) := by lib_ring
  rw [e]
  exact P.nn_add _ _ ha (P.nn_mul _ _ (P.nn_sq a) hb)

/-- plain Cauchy–Schwarz: (sum f)^2 <= |l| * sum f^2. -/
theorem cs1 {X : Type} (P : Pos K) (f : X → R) (l : List X) :
    P.nn (sub K (K.mul (cnt K l) (sL K (fun x => K.mul (f x) (f x)) l)) (K.mul (sL K f l) (sL K f l))) := by
  have hone : ∀ x : X, P.nn (sub K K.one (K.mul ((fun _ => K.one) x) ((fun _ => K.one) x))) := by
    intro x
    have e : sub K K.one (K.mul ((fun _ : X => K.one) x) ((fun _ : X => K.one) x)) = K.zero := by
      show sub K K.one (K.mul K.one K.one) = K.zero
      lib_ring
    rw [e]; exact P.nn_zero
  have h := one_remove K P (fun _ => K.one) f hone l
  rw [sB_pr, sC_pr] at h
  have e1 : sL K (fun x => K.mul ((fun _ : X => K.one) x) (f x)) l = sL K f l :=
    sL_congr K _ _ (fun x => by show K.mul K.one (f x) = f x; lib_ring) l
  rw [e1] at h
  exact h

theorem cnt_tk (n : Nat) : cnt K (allV n) = tk K n := by
  rw [cnt_sL, cnt_allV]

theorem sum_const (n : Nat) (c : R) : sL K (fun _ => c) (allV n) = K.mul c (tk K n) := by
  rw [← cnt_allV K n, mul_sL]
  exact sL_congr K _ _ (fun _ => by lib_ring) (allV n)

/-- the cylinder sum X. -/
def Xc (n : Nat) (A B C : List Bool → List Bool → R) : R :=
  sL K (fun z => sL K (fun u => K.mul (C u z) (sL K (fun v => Hc K A B z u v) (allV n))) (allV n)) (allV n)

/-- the pair sum T(v, w) left after the first cylinder removal. -/
def Tc (n : Nat) (A B : List Bool → List Bool → R) (v w : List Bool) : R :=
  sL K (fun z => K.mul (K.mul (B v z) (B w z))
    (sL K (fun u => K.mul (K.mul (A u v) (A u w)) (sgn K (ipM (xorV v w) u z))) (allV n))) (allV n)

/-- step A: X^2 <= 2^n 2^n sum_(v,w) T(v,w). -/
theorem stepA (P : Pos K) (n : Nat) (A B C : List Bool → List Bool → R)
    (hC : ∀ u z, P.nn (sub K K.one (K.mul (C u z) (C u z)))) :
    P.nn (sub K (K.mul (tk K n) (K.mul (tk K n) (sL K (fun v => sL K (fun w => Tc K n A B v w) (allV n)) (allV n))))
      (K.mul (Xc K n A B C) (Xc K n A B C))) := by
  have h := cyl_step K P C hC (fun z u v => Hc K A B z u v) (allV n) (allV n) (allV n)
  rw [cnt_tk, ← mul_sL, regroup K n A B] at h
  exact h

/-- step B: (sum_(v,w) T)^2 <= 2^n 2^n sum_(v,w) T^2. -/
theorem stepB (P : Pos K) (n : Nat) (T : List Bool → List Bool → R) :
    P.nn (sub K (K.mul (tk K n) (K.mul (tk K n) (sL K (fun v => sL K (fun w => K.mul (T v w) (T v w)) (allV n)) (allV n))))
      (K.mul (sL K (fun v => sL K (fun w => T v w) (allV n)) (allV n)) (sL K (fun v => sL K (fun w => T v w) (allV n)) (allV n)))) := by
  have h1 := cs1 K P (fun v => sL K (fun w => T v w) (allV n)) (allV n)
  rw [cnt_tk] at h1
  have h2 : P.nn (sub K (sL K (fun v => K.mul (tk K n) (sL K (fun w => K.mul (T v w) (T v w)) (allV n))) (allV n))
      (sL K (fun v => K.mul (sL K (fun w => T v w) (allV n)) (sL K (fun w => T v w) (allV n))) (allV n))) := by
    apply sL_le K P
    intro v
    have h := cs1 K P (fun w => T v w) (allV n)
    rw [cnt_tk] at h
    exact h
  rw [← mul_sL] at h2
  have h3 := mul_le K P (tk K n) _ _ (tk_nn K P n) h2
  exact le_trans' K P _ _ _ h1 h3

/-- step C: for one pair, 2 T(v,w)^2 <= 2 * 2^n 2^n 2^n fw(v xor w). -/
theorem stepC (P : Pos K) (n : Nat) (A B : List Bool → List Bool → R)
    (hA : ∀ u v, P.nn (sub K K.one (K.mul (A u v) (A u v))))
    (hB : ∀ v z, P.nn (sub K K.one (K.mul (B v z) (B v z))))
    (v w : List Bool) (hv : lenN v = n) (hw : lenN w = n) :
    P.nn (sub K (K.add (K.mul (tk K n) (K.mul (tk K n) (K.mul (tk K n) (fw K (xorV v w)))))
                       (K.mul (tk K n) (K.mul (tk K n) (K.mul (tk K n) (fw K (xorV v w))))))
      (K.add (K.mul (Tc K n A B v w) (Tc K n A B v w)) (K.mul (Tc K n A B v w) (Tc K n A B v w)))) := by
  have hd : lenN (xorV v w) = n := (len_xor v w (hv.trans hw.symm)).trans hv
  have hL := lindseyM K P n (xorV v w) hd (fun z => K.mul (B v z) (B w z)) (fun u => K.mul (A u v) (A u w))
    (fun z => prod_sq K P _ _ (hB v z) (hB w z))
  have eT : sL K (fun z => K.mul ((fun z => K.mul (B v z) (B w z)) z)
      (sL K (fun u => K.mul ((fun u => K.mul (A u v) (A u w)) u) (sgn K (ipM (xorV v w) z u))) (allV n))) (allV n)
      = Tc K n A B v w := by
    unfold Tc
    apply sL_congr K
    intro z
    show K.mul (K.mul (B v z) (B w z)) (sL K (fun u => K.mul (K.mul (A u v) (A u w)) (sgn K (ipM (xorV v w) z u))) (allV n)) = _
    rw [sL_congr K (fun u => K.mul (K.mul (A u v) (A u w)) (sgn K (ipM (xorV v w) z u)))
      (fun u => K.mul (K.mul (A u v) (A u w)) (sgn K (ipM (xorV v w) u z)))
      (fun u => by rw [ipM_swap23 (xorV v w) z u]) (allV n)]
  rw [eT] at hL
  have hP := pair_le K P n (xorV v w) hd (fun u => K.mul (A u v) (A u w)) (fun u => prod_sq K P _ _ (hA u v) (hA u w))
  generalize Tc K n A B v w = t at hL ⊢
  generalize sL K (fun v' => sL K (fun w' => K.mul (K.mul ((fun u => K.mul (A u v) (A u w)) v') ((fun u => K.mul (A u v) (A u w)) w'))
    (mI K n (xorV v w) v' w')) (allV n)) (allV n) = S at hL hP
  have h2 : P.nn (sub K (K.mul (tk K n) (K.add S S)) (K.add (K.mul t t) (K.mul t t))) := by
    have e : sub K (K.mul (tk K n) (K.add S S)) (K.add (K.mul t t) (K.mul t t))
        = K.add (sub K (K.mul (tk K n) S) (K.mul t t)) (sub K (K.mul (tk K n) S) (K.mul t t)) := by lib_ring
    rw [e]; exact P.nn_add _ _ hL hL
  have h3 := mul_le K P (tk K n) _ _ (tk_nn K P n) hP
  have h4 := le_trans' K P _ _ _ h2 h3
  have e : K.mul (tk K n) (K.add (K.mul (tk K n) (K.mul (tk K n) (fw K (xorV v w)))) (K.mul (tk K n) (K.mul (tk K n) (fw K (xorV v w)))))
      = K.add (K.mul (tk K n) (K.mul (tk K n) (K.mul (tk K n) (fw K (xorV v w))))) (K.mul (tk K n) (K.mul (tk K n) (K.mul (tk K n) (fw K (xorV v w))))) := by
    lib_ring
  rw [e] at h4
  exact h4

/-- the weights sum: sum_v sum_w fw(v xor w) = 2^n 3^n. -/
theorem fw_pairs (n : Nat) : sL K (fun v => sL K (fun w => fw K (xorV v w)) (allV n)) (allV n) = K.mul (th K n) (tk K n) := by
  rw [sL_congr K _ (fun _ => th K n) (fun v => by rw [xorV_shift K n v (fw K), fw_sum]) (allV n), sum_const]

/-- **gip3_cyl**: the three-player cylinder-intersection bound for the masked inner product. -/
theorem gip3_cyl (P : Pos K) (n : Nat) (A B C : List Bool → List Bool → R)
    (hA : ∀ u v, P.nn (sub K K.one (K.mul (A u v) (A u v))))
    (hB : ∀ v z, P.nn (sub K K.one (K.mul (B v z) (B v z))))
    (hC : ∀ u z, P.nn (sub K K.one (K.mul (C u z) (C u z)))) :
    P.nn (sub K
      (K.add (K.mul (K.mul (K.mul (K.mul (tk K n) (tk K n)) (K.mul (tk K n) (tk K n))) (K.mul (K.mul (tk K n) (tk K n)) (K.mul (tk K n) (tk K n))))
                    (K.mul (K.mul (tk K n) (tk K n)) (th K n)))
             (K.mul (K.mul (K.mul (K.mul (tk K n) (tk K n)) (K.mul (tk K n) (tk K n))) (K.mul (K.mul (tk K n) (tk K n)) (K.mul (tk K n) (tk K n))))
                    (K.mul (K.mul (tk K n) (tk K n)) (th K n))))
      (K.add (K.mul (K.mul (Xc K n A B C) (Xc K n A B C)) (K.mul (Xc K n A B C) (Xc K n A B C)))
             (K.mul (K.mul (Xc K n A B C) (Xc K n A B C)) (K.mul (Xc K n A B C) (Xc K n A B C))))) := by
  have hA' := stepA K P n A B C hC
  have hB' := stepB K P n (Tc K n A B)
  -- step C summed over the pairs
  have hC1 : P.nn (sub K
      (sL K (fun v => sL K (fun w => K.add (K.mul (tk K n) (K.mul (tk K n) (K.mul (tk K n) (fw K (xorV v w)))))
                                           (K.mul (tk K n) (K.mul (tk K n) (K.mul (tk K n) (fw K (xorV v w)))))) (allV n)) (allV n))
      (sL K (fun v => sL K (fun w => K.add (K.mul (Tc K n A B v w) (Tc K n A B v w)) (K.mul (Tc K n A B v w) (Tc K n A B v w))) (allV n)) (allV n))) :=
    len_le K P n _ _ (fun v hv => len_le K P n _ _ (fun w hw => stepC K P n A B hA hB v w hv hw))
  have eL : sL K (fun v => sL K (fun w => K.add (K.mul (tk K n) (K.mul (tk K n) (K.mul (tk K n) (fw K (xorV v w)))))
                                           (K.mul (tk K n) (K.mul (tk K n) (K.mul (tk K n) (fw K (xorV v w)))))) (allV n)) (allV n)
      = K.add (K.mul (tk K n) (K.mul (tk K n) (K.mul (tk K n) (K.mul (th K n) (tk K n)))))
              (K.mul (tk K n) (K.mul (tk K n) (K.mul (tk K n) (K.mul (th K n) (tk K n))))) := by
    rw [sL_congr K _ _ (fun v => by rw [sL_add, ← mul_sL, ← mul_sL, ← mul_sL]) (allV n), sL_add, ← mul_sL, ← mul_sL, ← mul_sL, fw_pairs]
  have eR : sL K (fun v => sL K (fun w => K.add (K.mul (Tc K n A B v w) (Tc K n A B v w)) (K.mul (Tc K n A B v w) (Tc K n A B v w))) (allV n)) (allV n)
      = K.add (sL K (fun v => sL K (fun w => K.mul (Tc K n A B v w) (Tc K n A B v w)) (allV n)) (allV n))
              (sL K (fun v => sL K (fun w => K.mul (Tc K n A B v w) (Tc K n A B v w)) (allV n)) (allV n)) := by
    rw [sL_congr K _ _ (fun v => sL_add K _ _ (allV n)) (allV n), sL_add]
  rw [eL, eR] at hC1
  have ht := tk_nn K P n
  generalize sL K (fun v => sL K (fun w => K.mul (Tc K n A B v w) (Tc K n A B v w)) (allV n)) (allV n) = Z at hB' hC1
  generalize sL K (fun v => sL K (fun w => Tc K n A B v w) (allV n)) (allV n) = Y at hA' hB'
  generalize Xc K n A B C = X at hA' ⊢
  generalize tk K n = t at hA' hB' hC1 ht ⊢
  generalize th K n = h at hC1 ⊢
  have hS := sq_mono K P (K.mul X X) (K.mul t (K.mul t Y)) (P.nn_sq X) hA'
  have hc4 : P.nn (K.mul (K.mul t t) (K.mul t t)) := P.nn_mul _ _ (P.nn_mul _ _ ht ht) (P.nn_mul _ _ ht ht)
  have hc6 : P.nn (K.mul (K.mul (K.mul t t) (K.mul t t)) (K.mul t t)) := P.nn_mul _ _ hc4 (P.nn_mul _ _ ht ht)
  have hB4 := mul_le K P (K.mul (K.mul t t) (K.mul t t)) _ _ hc4 hB'
  have hC6 := mul_le K P (K.mul (K.mul (K.mul t t) (K.mul t t)) (K.mul t t)) _ _ hc6 hC1
  have e : sub K
      (K.add (K.mul (K.mul (K.mul (K.mul t t) (K.mul t t)) (K.mul (K.mul t t) (K.mul t t))) (K.mul (K.mul t t) h))
             (K.mul (K.mul (K.mul (K.mul t t) (K.mul t t)) (K.mul (K.mul t t) (K.mul t t))) (K.mul (K.mul t t) h)))
      (K.add (K.mul (K.mul X X) (K.mul X X)) (K.mul (K.mul X X) (K.mul X X)))
      = K.add (sub K (K.mul (K.mul (K.mul (K.mul t t) (K.mul t t)) (K.mul t t))
                       (K.add (K.mul t (K.mul t (K.mul t (K.mul h t)))) (K.mul t (K.mul t (K.mul t (K.mul h t))))))
                     (K.mul (K.mul (K.mul (K.mul t t) (K.mul t t)) (K.mul t t)) (K.add Z Z)))
          (K.add (K.add (sub K (K.mul (K.mul (K.mul t t) (K.mul t t)) (K.mul t (K.mul t Z))) (K.mul (K.mul (K.mul t t) (K.mul t t)) (K.mul Y Y)))
                        (sub K (K.mul (K.mul (K.mul t t) (K.mul t t)) (K.mul t (K.mul t Z))) (K.mul (K.mul (K.mul t t) (K.mul t t)) (K.mul Y Y))))
                 (K.add (sub K (K.mul (K.mul t (K.mul t Y)) (K.mul t (K.mul t Y))) (K.mul (K.mul X X) (K.mul X X)))
                        (sub K (K.mul (K.mul t (K.mul t Y)) (K.mul t (K.mul t Y))) (K.mul (K.mul X X) (K.mul X X))))) := by
    lib_ring
  rw [e]
  exact P.nn_add _ _ hC6 (P.nn_add _ _ (P.nn_add _ _ hB4 hB4) (P.nn_add _ _ hS hS))

end LibAccGip3Cyl
#print axioms LibAccGip3Cyl.prod_sq
#print axioms LibAccGip3Cyl.cs1
#print axioms LibAccGip3Cyl.cnt_tk
#print axioms LibAccGip3Cyl.sum_const
#print axioms LibAccGip3Cyl.stepA
#print axioms LibAccGip3Cyl.stepB
#print axioms LibAccGip3Cyl.stepC
#print axioms LibAccGip3Cyl.fw_pairs
#print axioms LibAccGip3Cyl.gip3_cyl
