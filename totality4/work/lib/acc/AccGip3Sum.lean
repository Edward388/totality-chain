/-
  lib/acc/AccGip3Sum.lean — T46 shared library, P vs NP cell 5' (round 1582, route F1 step 7d). The three-player
  bound for the masked inner product, averaged over the mask. Over any commutative ring with a positive cone, for
  phi, psi on {0,1}^n with phi^2 <= 1 and psi^2 <= 1, all sums over allV n:
    2 * sum_z (sum_u phi u * sum_v psi v * sgn (ipM z u v))^2  <=  2 * 2^n * 2^n * 2^n * 3^n           (gip3_sum)
  so the squared correlation of a two-player rectangle with (-1)^GIP(z,u,v), averaged over z and divided by 4^(2n),
  is at most (3/4)^n. Proof: lindseyM for each z (len_le), mI_sum to average the mask, xorV_shift and fw_sum for the
  remaining sum, and 2 psi_v psi_w <= psi_v^2 + psi_w^2 <= 2 for the weights (fw_nn, tk_nn).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMaskCount
namespace LibAccGip3Sum
set_option autoImplicit false
open DetChain LibRing LibCS LibAccDiscStep LibAccDiscCS
open LibAccGipBias (sgn allV tk pre sL_app sL_pre cnt_allV)
open LibAccXorShift (xorV xorV_shift)
open LibAccIpOrth (lenN)
open LibAccSumDelta (sL_swap sL_add)
open LibAccLindsey (len_congr len_xor)
open LibAccLindseyRect (sL_le tk_nn)
open LibAccDiscIter (le_trans' mul_le)
open LibAccIp3Orth (ipM)
open LibAccLindseyM (mI lindseyM)
open LibAccMaskCount (fw th fw_sum mI_sum)

variable {R : Type} (K : CRing R)

theorem sub_add4 (a b c d : R) : sub K (K.add a b) (K.add c d) = K.add (sub K a c) (sub K b d) := by lib_ring

/-- inequalities between sums over allV n only need to hold on lists of length n. -/
theorem len_le (P : Pos K) : ∀ (n : Nat) (f g : List Bool → R), (∀ v, lenN v = n → P.nn (sub K (g v) (f v))) →
    P.nn (sub K (sL K g (allV n)) (sL K f (allV n)))
  | 0, f, g, h => by
    have e : sub K (sL K g (allV 0)) (sL K f (allV 0)) = sub K (g []) (f []) := by
      show sub K (K.add (g []) K.zero) (K.add (f []) K.zero) = _
      lib_ring
    rw [e]; exact h [] rfl
  | n + 1, f, g, h => by
    show P.nn (sub K (sL K g (pre true (allV n) ++ pre false (allV n))) (sL K f (pre true (allV n) ++ pre false (allV n))))
    rw [sL_app, sL_app, sL_pre, sL_pre, sL_pre, sL_pre, sub_add4]
    exact P.nn_add _ _
      (len_le P n (fun v => f (true :: v)) (fun v => g (true :: v)) (fun v hv => h (true :: v) (congrArg Nat.succ hv)))
      (len_le P n (fun v => f (false :: v)) (fun v => g (false :: v)) (fun v hv => h (false :: v) (congrArg Nat.succ hv)))

theorem fw_nn (P : Pos K) : ∀ d : List Bool, P.nn (fw K d)
  | [] => by
    have e : K.one = K.mul K.one K.one := by lib_ring
    show P.nn K.one
    rw [e]; exact P.nn_sq _
  | true :: d => fw_nn P d
  | false :: d => P.nn_add _ _ (fw_nn P d) (fw_nn P d)

/-- the rectangle correlation for the mask z. -/
def Cz (n : Nat) (phi psi : List Bool → R) (z : List Bool) : R :=
  sL K (fun u => K.mul (phi u) (sL K (fun v => K.mul (psi v) (sgn K (ipM z u v))) (allV n))) (allV n)

/-- the right side of lindseyM for the mask z. -/
def Sz (n : Nat) (psi : List Bool → R) (z : List Bool) : R :=
  sL K (fun v => sL K (fun w => K.mul (K.mul (psi v) (psi w)) (mI K n z v w)) (allV n)) (allV n)

/-- averaging the right side of lindseyM over the masks. -/
theorem sum_Sz (n : Nat) (psi : List Bool → R) :
    sL K (fun z => Sz K n psi z) (allV n)
      = sL K (fun v => sL K (fun w => K.mul (K.mul (psi v) (psi w)) (K.mul (tk K n) (fw K (xorV v w)))) (allV n)) (allV n) := by
  unfold Sz
  rw [sL_swap K (fun z v => sL K (fun w => K.mul (K.mul (psi v) (psi w)) (mI K n z v w)) (allV n)) (allV n) (allV n)]
  apply len_congr K n
  intro v hv
  show sL K (fun z => sL K (fun w => K.mul (K.mul (psi v) (psi w)) (mI K n z v w)) (allV n)) (allV n) = _
  rw [sL_swap K (fun z w => K.mul (K.mul (psi v) (psi w)) (mI K n z v w)) (allV n) (allV n)]
  apply len_congr K n
  intro w hw
  show sL K (fun z => K.mul (K.mul (psi v) (psi w)) (mI K n z v w)) (allV n) = _
  rw [← mul_sL, mI_sum K n v w ((len_xor v w (hv.trans hw.symm)).trans hv)]

/-- the weights: twice the psi-weighted sum is at most twice 2^n * 2^n * 3^n. -/
theorem weight_le (P : Pos K) (n : Nat) (psi : List Bool → R) (hpsi : ∀ v, P.nn (sub K K.one (K.mul (psi v) (psi v)))) :
    P.nn (sub K (K.add (K.mul (tk K n) (K.mul (tk K n) (th K n))) (K.mul (tk K n) (K.mul (tk K n) (th K n))))
      (K.add (sL K (fun v => sL K (fun w => K.mul (K.mul (psi v) (psi w)) (K.mul (tk K n) (fw K (xorV v w)))) (allV n)) (allV n))
             (sL K (fun v => sL K (fun w => K.mul (K.mul (psi v) (psi w)) (K.mul (tk K n) (fw K (xorV v w)))) (allV n)) (allV n)))) := by
  have hw : ∀ v w, P.nn (sub K (K.add (K.mul (tk K n) (fw K (xorV v w))) (K.mul (tk K n) (fw K (xorV v w))))
      (K.add (K.mul (K.mul (psi v) (psi w)) (K.mul (tk K n) (fw K (xorV v w))))
             (K.mul (K.mul (psi v) (psi w)) (K.mul (tk K n) (fw K (xorV v w)))))) := by
    intro v w
    have e : sub K (K.add (K.mul (tk K n) (fw K (xorV v w))) (K.mul (tk K n) (fw K (xorV v w))))
        (K.add (K.mul (K.mul (psi v) (psi w)) (K.mul (tk K n) (fw K (xorV v w))))
               (K.mul (K.mul (psi v) (psi w)) (K.mul (tk K n) (fw K (xorV v w)))))
        = K.mul (K.add (K.add (sub K K.one (K.mul (psi v) (psi v))) (sub K K.one (K.mul (psi w) (psi w))))
                  (K.mul (sub K (psi v) (psi w)) (sub K (psi v) (psi w))))
                (K.mul (tk K n) (fw K (xorV v w))) := by lib_ring
    rw [e]
    exact P.nn_mul _ _ (P.nn_add _ _ (P.nn_add _ _ (hpsi v) (hpsi w)) (P.nn_sq _))
      (P.nn_mul _ _ (tk_nn K P n) (fw_nn K P _))
  have hs := sL_le K P _ _ (fun v => sL_le K P _ _ (fun w => hw v w) (allV n)) (allV n)
  have eG : sL K (fun v => sL K (fun w => K.add (K.mul (tk K n) (fw K (xorV v w))) (K.mul (tk K n) (fw K (xorV v w)))) (allV n)) (allV n)
      = K.add (K.mul (tk K n) (K.mul (tk K n) (th K n))) (K.mul (tk K n) (K.mul (tk K n) (th K n))) := by
    have e1 : ∀ v, sL K (fun w => K.add (K.mul (tk K n) (fw K (xorV v w))) (K.mul (tk K n) (fw K (xorV v w)))) (allV n)
        = K.add (K.mul (tk K n) (th K n)) (K.mul (tk K n) (th K n)) := by
      intro v
      rw [sL_add, ← mul_sL, xorV_shift K n v (fw K), fw_sum]
    rw [sL_congr K _ _ e1 (allV n), sL_add, ← mul_sL]
    have ec : sL K (fun _ => K.one) (allV n) = tk K n := cnt_allV K n
    have e2 : ∀ c : R, sL K (fun _ => c) (allV n) = K.mul c (tk K n) := by
      intro c
      rw [← ec, mul_sL]
      exact sL_congr K _ _ (fun _ => by lib_ring) (allV n)
    rw [e2]
    lib_ring
  have eF : sL K (fun v => sL K (fun w => K.add (K.mul (K.mul (psi v) (psi w)) (K.mul (tk K n) (fw K (xorV v w))))
      (K.mul (K.mul (psi v) (psi w)) (K.mul (tk K n) (fw K (xorV v w))))) (allV n)) (allV n)
      = K.add (sL K (fun v => sL K (fun w => K.mul (K.mul (psi v) (psi w)) (K.mul (tk K n) (fw K (xorV v w)))) (allV n)) (allV n))
              (sL K (fun v => sL K (fun w => K.mul (K.mul (psi v) (psi w)) (K.mul (tk K n) (fw K (xorV v w)))) (allV n)) (allV n)) := by
    rw [sL_congr K _ _ (fun v => sL_add K _ _ (allV n)) (allV n), sL_add]
  rw [eG, eF] at hs
  exact hs

/-- **gip3_sum**: the three-player bound for the masked inner product, averaged over the mask. -/
theorem gip3_sum (P : Pos K) (n : Nat) (phi psi : List Bool → R)
    (hphi : ∀ u, P.nn (sub K K.one (K.mul (phi u) (phi u))))
    (hpsi : ∀ v, P.nn (sub K K.one (K.mul (psi v) (psi v)))) :
    P.nn (sub K (K.add (K.mul (tk K n) (K.mul (tk K n) (K.mul (tk K n) (th K n))))
                       (K.mul (tk K n) (K.mul (tk K n) (K.mul (tk K n) (th K n)))))
      (K.add (sL K (fun z => K.mul (Cz K n phi psi z) (Cz K n phi psi z)) (allV n))
             (sL K (fun z => K.mul (Cz K n phi psi z) (Cz K n phi psi z)) (allV n)))) := by
  have h1 : P.nn (sub K (sL K (fun z => K.mul (tk K n) (Sz K n psi z)) (allV n))
      (sL K (fun z => K.mul (Cz K n phi psi z) (Cz K n phi psi z)) (allV n))) :=
    len_le K P n _ _ (fun z hz => lindseyM K P n z hz phi psi hphi)
  rw [← mul_sL, sum_Sz] at h1
  have h2 := weight_le K P n psi hpsi
  generalize sL K (fun z => K.mul (Cz K n phi psi z) (Cz K n phi psi z)) (allV n) = A at h1 ⊢
  generalize sL K (fun v => sL K (fun w => K.mul (K.mul (psi v) (psi w)) (K.mul (tk K n) (fw K (xorV v w)))) (allV n)) (allV n) = Q at h1 h2
  have h3 := mul_le K P (tk K n) _ _ (tk_nn K P n) h2
  have h4 : P.nn (sub K (K.mul (tk K n) (K.add Q Q)) (K.add A A)) := by
    have e : sub K (K.mul (tk K n) (K.add Q Q)) (K.add A A) = K.add (sub K (K.mul (tk K n) Q) A) (sub K (K.mul (tk K n) Q) A) := by
      lib_ring
    rw [e]; exact P.nn_add _ _ h1 h1
  have h5 := le_trans' K P _ _ _ h4 h3
  have e : K.mul (tk K n) (K.add (K.mul (tk K n) (K.mul (tk K n) (th K n))) (K.mul (tk K n) (K.mul (tk K n) (th K n))))
      = K.add (K.mul (tk K n) (K.mul (tk K n) (K.mul (tk K n) (th K n)))) (K.mul (tk K n) (K.mul (tk K n) (K.mul (tk K n) (th K n)))) := by
    lib_ring
  rw [e] at h5
  exact h5

end LibAccGip3Sum

#print axioms LibAccGip3Sum.sub_add4
#print axioms LibAccGip3Sum.len_le
#print axioms LibAccGip3Sum.fw_nn
#print axioms LibAccGip3Sum.sum_Sz
#print axioms LibAccGip3Sum.weight_le
#print axioms LibAccGip3Sum.gip3_sum
